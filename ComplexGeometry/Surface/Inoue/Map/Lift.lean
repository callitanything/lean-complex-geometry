module

import ComplexGeometry.Surface.Inoue.Upper.Linear
public import ComplexGeometry.Surface.Inoue.Upper.Family.Conjugacy
public import ComplexGeometry.Surface.Inoue.Upper.Family.Equivariance
import ComplexGeometry.Manifold.Open.OpenScalar
import ComplexGeometry.Surface.Inoue.Action.Diagonal
import ComplexGeometry.Surface.Inoue.HeightBound
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# An equivariant holomorphic lift is constant or triangular affine
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry.InouePlane.Intertwines

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
  {H K : Subgroup UpperAffine} {p : InouePlane → X} {q : InouePlane → Y}
  (hp : IsQuotientCoveringMap p H) (hq : IsQuotientCoveringMap q K)
  (hH : IsInoueGroup H) (hK : IsInoueGroup K)
  {F : InouePlane → InouePlane} (h : Intertwines H K F)
  (hF : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ F)

include h hp hq hH hK hF

theorem affine_of_first {c d : ℝ} (hc : 0 < c)
    (h₁ : ∀ x, (F x).val.1 = c * x.val.1 + d) :
    ∃ A : UpperAffine, A.MapsGroup H K ∧ ∀ x, F x = A • x := by
  have h₂ : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ∞ (fun z ↦ (F z).val.2) :=
    contDiff_snd.contMDiff.comp (contMDiff_subtypeVal.comp hF)
  obtain ⟨v, hv, he⟩ := exists_open_scalar h₂
  obtain ⟨r, s, t, ha⟩ := affine_vertical hp hH.expanding hK hv (h.second_law h₁ he)
  have hr : r ≠ 0 := by
    obtain ⟨x, y, hxy, hne⟩ := nonconstant_on_vertical_of_affine
      hq.isCoveringMap hH.expanding hF.continuous (fun g z ↦ by
        obtain ⟨k, hk⟩ := h g
        rw [hk, hq.map_smul]) hc h₁
    intro hz
    apply hne
    apply Subtype.ext
    apply Prod.ext
    · rw [h₁, h₁, hxy]
    rw [← he x, ← he y, ha, ha, hz, zero_mul, zero_mul, hxy]
  let A : UpperAffine := ⟨c, d, r, s, t, hc, hr⟩
  have heq (x : InouePlane) : F x = A • x :=
    Subtype.ext (Prod.ext (h₁ x) ((he x).symm.trans (ha x)))
  refine ⟨A, A.mapsGroup_iff.mpr (fun g ↦ ?_), heq⟩
  obtain ⟨k, hk⟩ := h g
  exact ⟨k, fun x ↦ by rw [← heq, ← heq, hk]⟩

theorem cases :
    (∀ x, F x = F base) ∨ ∃ A : UpperAffine, A.MapsGroup H K ∧ ∀ x, F x = A • x := by
  rcases h.horizontal_cases hH hF with h₁ | ⟨c, d, hc, h₁⟩
  · exact .inl (h.constant_of_first hp hH hK hF h₁)
  exact .inr (h.affine_of_first hp hq hH hK hF hc h₁)

end ComplexGeometry.InouePlane.Intertwines
