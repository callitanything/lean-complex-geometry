module

import ComplexGeometry.Surface.Inoue.Action.Diagonal
import ComplexGeometry.Surface.Inoue.Upper.Horizontal
import ComplexGeometry.Manifold.Translation.TranslationCover
import ComplexGeometry.Topology.Covering.Homology.LiftPowers
public import ComplexGeometry.Surface.Inoue.Basic

/-!
# Holomorphic lifts intertwining two Inoue actions
-/

@[expose] public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry.InouePlane

/-- A map takes each transformation in the source to a transformation in
the target. No injectivity or finite-index assumption is imposed. -/
def Intertwines (H K : Subgroup UpperAffine) (F : InouePlane → InouePlane) : Prop :=
  ∀ g : H, ∃ k : K, ∀ x, F (g • x) = k • F x

namespace Intertwines

variable {H K : Subgroup UpperAffine} {F : InouePlane → InouePlane}

theorem of_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : InouePlane → X} {q : InouePlane → Y} (hp : IsQuotientCoveringMap p H)
    (hq : IsQuotientCoveringMap q K) {f : X → Y} (hF : Continuous F)
    (he : q ∘ F = f ∘ p) : Intertwines H K F := by
  intro g
  refine exists_smul_lift_period hq hF g (fun x ↦ ?_)
  change (q ∘ F) (g • x) = (q ∘ F) x
  rw [he, comp_apply, comp_apply, hp.map_smul]

variable (h : Intertwines H K F)
include h

theorem horizontal_cases (hH : IsInoueGroup H)
    (hF : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ F) :
    (∀ x, (F x).val.1 = (F base).val.1) ∨
      ∃ c d : ℝ, 0 < c ∧ ∀ x, (F x).val.1 = c * x.val.1 + d := by
  have h₁ : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ∞ (fun x ↦ (F x).val.1) :=
    contDiff_fst.contMDiff.comp (contMDiff_subtypeVal.comp hF)
  apply hH.expanding.horizontal_cases h₁ (fun x ↦ (F x).property)
  intro g
  obtain ⟨k, hk⟩ := h g
  refine ⟨k.val.a, k.val.b, k.val.pos, fun x ↦ ?_⟩
  exact congrArg (fun z : InouePlane ↦ z.val.1) (hk x)

theorem constant_of_first {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {p : InouePlane → X} (hp : IsQuotientCoveringMap p H)
    (hH : IsInoueGroup H) (hK : IsInoueGroup K)
    (hF : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ F)
    (h₁ : ∀ x, (F x).val.1 = (F base).val.1) (x : InouePlane) : F x = F base := by
  have h₂ : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ∞ (fun z ↦ (F z).val.2) :=
    contDiff_snd.contMDiff.comp (contMDiff_subtypeVal.comp hF)
  apply Subtype.ext
  apply Prod.ext (h₁ x)
  refine eq_of_rank_one_translation hp (hH.rank_one hp) h₂ (fun g ↦ ?_) x base
  obtain ⟨k, hk⟩ := h g
  have he : k.val.a * height (F base) = height (F base) := by
    rw [← height_smul]
    change height (k • F base) = _
    rw [← hk]
    exact congrArg Complex.im (h₁ _)
  have ha := mul_right_cancel₀ (height_pos (F base)).ne' (he.trans (one_mul _).symm)
  refine ⟨k.val.s * (F base).val.1 + k.val.t, fun y ↦ ?_⟩
  rw [hk]
  change k.val.r * (F y).val.2 + (k.val.s * (F y).val.1 + k.val.t) = _
  rw [hK.r_eq_one k ha, one_mul, h₁ y]

/-- The first-coordinate slope determines the image of the height character. -/
theorem second_law {c d : ℝ}
    (h₁ : ∀ x, (F x).val.1 = c * x.val.1 + d)
    {v : ℂ × ℂ → ℂ} (hv : ∀ x : InouePlane, v x.val = (F x).val.2) (g : H) :
    ∃ k : K, k.val.a = g.val.a ∧ ∃ s t : ℂ,
      ∀ x : InouePlane, v (g • x).val = k.val.r * v x.val + s * x.val.1 + t := by
  obtain ⟨k, hk⟩ := h g
  have hh (x : InouePlane) : height (F x) = c * height x := by simp [height, h₁ x]
  have he : k.val.a * height (F base) = g.val.a * height (F base) := by
    rw [← height_smul]
    change height (k • F base) = _
    rw [← hk, hh, hh base]
    change c * height (g.val • base) = _
    rw [height_smul]
    ring
  refine ⟨k, mul_right_cancel₀ (height_pos (F base)).ne' he, k.val.s * c,
    k.val.s * d + k.val.t, fun x ↦ ?_⟩
  rw [hv, hv, hk]
  change k.val.r * (F x).val.2 + (k.val.s * (F x).val.1 + k.val.t) = _
  rw [h₁]
  ring

end Intertwines

end ComplexGeometry.InouePlane
