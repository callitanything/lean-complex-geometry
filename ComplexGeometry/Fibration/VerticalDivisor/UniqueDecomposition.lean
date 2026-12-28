module

public import ComplexGeometry.Fibration.DirectImage.RankOne.NormalizedImage
public import ComplexGeometry.Fibration.VerticalDivisor.UniqueDirectImage
public import ComplexGeometry.Fibration.Evaluation.Ratio.FibreRatioUnique

/-!
# Uniqueness of normalized vertical decompositions of a line

The conclusion records the sections and their ratios, with no requirement
that the two local component presentations use the same indices.
-/

public section

open CategoryTheory Opposite Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [SecondCountableTopology M] (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  {A : LineCocycle ℂ B ι} {K : LineCocycle E M κ}
  {ν : Type*} {L : LineCocycle E M ν} {u : L.sections}
  (φ : ((A.pullback hp).tensor L).Iso K)
  {q : B → ℚ} (h : ∀ b, HasFibreRatioAt hp u b (q b))
  (hq : ∀ b, q b < 1)
  {μ σ : Type*} {C : LineCocycle ℂ B μ} {N : LineCocycle E M σ} {v : N.sections}
  (ψ : ((C.pullback hp).tensor N).Iso K)
  {r : B → ℚ} (g : ∀ b, HasFibreRatioAt hp v b (r b)) (hr : ∀ b, r b < 1)

include e ho hs hpr hconn φ h hq ψ g hr

theorem unique_vertical_decomposition :
    Nonempty (A.Iso C) ∧ (∃ d : L.Iso N, d.sectionsEquiv u = v) ∧ q = r := by
  let a : (A.pullback hp).Hom K := φ.toHomLine.sectionsEquiv u
  let c : (C.pullback hp).Hom K := ψ.toHomLine.sectionsEquiv v
  have ha : IsIso (directMap hp a) := (isIso_directMap_tensor_iff e hp ho hs hpr hconn φ h).mpr hq
  have hc : IsIso (directMap hp c) := (isIso_directMap_tensor_iff e hp ho hs hpr hconn ψ g).mpr hr
  obtain ⟨j, hj, _⟩ := existsUnique_directImage_comparison hp ha hc
  obtain ⟨d, hd⟩ := exists_directImage_remainder_iso hp ha hc
  let θ := φ.toHomLine.trans (d.trans ψ.toHomLine.symm)
  have hθ : θ.sectionsEquiv u = v := by
    apply ψ.toHomLine.sectionsEquiv.injective
    apply Subtype.ext
    funext x
    have hh := congrFun (congrArg Subtype.val hd) x
    simp only [Iso.sectionsEquiv_apply] at hh ⊢
    change ψ.toHomLine.hom.val x *
      ((ψ.toHomLine.hom.val x)⁻¹ * d.hom.val x * φ.toHomLine.hom.val x * u.val x) =
      ψ.toHomLine.hom.val x * v.val x
    change d.hom.val x * (φ.toHomLine.hom.val x * u.val x) =
      ψ.toHomLine.hom.val x * v.val x at hh
    rw [← hh]
    calc
      _ = (ψ.toHomLine.hom.val x * (ψ.toHomLine.hom.val x)⁻¹) *
          (d.hom.val x * (φ.toHomLine.hom.val x * u.val x)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (ψ.toHomLine.ne_zero x), one_mul]
  refine ⟨⟨j⟩, ⟨θ, hθ⟩, ?_⟩
  funext b
  have hh := (h b).map_iso θ
  rw [hθ] at hh
  exact hh.unique (g b) ho hpr.isClosedMap hs

end ComplexGeometry.LineCocycle
