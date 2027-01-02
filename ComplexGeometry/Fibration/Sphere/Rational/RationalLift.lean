module

import ComplexGeometry.Fibration.Sphere.Rational.RationalLinear
import ComplexGeometry.Fibration.Sphere.Edge.FirstEdge
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.Parallel.RegularRationalSections
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
public import ComplexGeometry.Sheaf.Period.Rational.RationalSectionModule

/-!
# Lifting rational sections to first cohomology of the total space
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {S : Set RiemannSphere} (hs : S.Finite)
  (hd : ∀ x, p x ∉ S → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))
  (hb₁ : firstBettiNumber X = 0) (hb₂ : bettiNumber X 2 = 0)

include hsurj hc hb₁ hb₂

/-- Every rational section on the regular open set has a unique realization
on the total space, characterized by its restrictions to all these fibers.
The assignment is linear over the rationals. -/
theorem existsUnique_rationalLift_sphere :
    ∃! L : rationalFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere))
      (⟨Sᶜ, hs.isClosed.isOpen_compl⟩ : Opens RiemannSphere) →ₗ[ℚ]
      holomorphicCohomology E X 1, ∀ γ,
      letI := FiniteDimensional.proper ℂ E
      letI := ChartedSpace.secondCountable_of_sigmaCompact E X
      let c := rationalValues hp (⟨Sᶜ, hs.isClosed.isOpen_compl⟩ : Opens RiemannSphere) γ
      ∀ (b : RiemannSphere) (hb : b ∉ S),
        let A := regularFiberAtlas e hp b (fun x hx ↦ hd x (hx.symm ▸ hb))
        letI := A.chartedSpace
        letI : CompactSpace ↥(p ⁻¹' {b}) :=
          isCompact_iff_compactSpace.mp (hp.continuous.isProperMap.isCompact_preimage isCompact_singleton)
        holomorphicCohomologyPullback A.contMDiff_val 1 (L γ) =
          rationalToHolomorphic F ↥(p ⁻¹' {b}) 1 (c.val ⟨b, hb⟩) := by
  let := FiniteDimensional.proper ℂ E
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  let T := existsUnique_rationalRealization_sphere hp hs hd e hsurj hc hb₁ hb₂
  let A := T.choose
  have hA := T.choose_spec
  let B := LinearEquiv.ofBijective (holomorphicFirstEdge hp)
    (bijective_holomorphicFirstEdge_sphere hp hp.continuous.isProperMap hsurj hc)
  let L := (B.symm.toLinearMap.restrictScalars ℚ).comp A
  refine ⟨L, ?_, ?_⟩
  · intro γ
    dsimp only
    intro b hb
    let C := regularFiberAtlas e hp b (fun x hx ↦ hd x (hx.symm ▸ hb))
    let : ChartedSpace F ↥(p ⁻¹' {b}) := C.chartedSpace
    have hv := hA.1 γ b hb
    rw [← holomorphicFirstValue_edge hp C.contMDiff_val (fun z ↦ z.property)]
    change holomorphicFirstValue hp C.contMDiff_val (fun z ↦ z.property)
      (B (B.symm (A γ))) = _
    rw [B.apply_symm_apply]
    exact hv
  · intro Q hQ
    have hcomp : ((holomorphicFirstEdge hp).restrictScalars ℚ).comp Q = A := by
      apply hA.2
      intro γ
      dsimp only
      intro b hb
      let C := regularFiberAtlas e hp b (fun x hx ↦ hd x (hx.symm ▸ hb))
      let : ChartedSpace F ↥(p ⁻¹' {b}) := C.chartedSpace
      change holomorphicFirstValue hp C.contMDiff_val (fun z ↦ z.property)
        (holomorphicFirstEdge hp (Q γ)) = _
      exact (holomorphicFirstValue_edge hp C.contMDiff_val
        (fun z ↦ z.property) (Q γ)).trans (hQ γ b hb)
    ext γ
    apply B.injective
    change holomorphicFirstEdge hp (Q γ) = B (B.symm (A γ))
    rw [B.apply_symm_apply]
    exact DFunLike.congr_fun hcomp γ

end ComplexGeometry
