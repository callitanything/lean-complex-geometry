module

import ComplexGeometry.Fibration.Sphere.Rational.RationalSection
public import ComplexGeometry.Sheaf.Period.Rational.RationalSectionModule
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.Parallel.RegularRationalSections
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic

/-!
# Linear realization of rational sections by global holomorphic sections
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

theorem existsUnique_rationalRealization_sphere :
    ∃! L : rationalFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere))
      (⟨Sᶜ, hs.isClosed.isOpen_compl⟩ : Opens RiemannSphere) →ₗ[ℚ]
      moduleCohomology (holomorphicFirstDirectImage hp) 0, ∀ γ,
      letI := FiniteDimensional.proper ℂ E
      letI := ChartedSpace.secondCountable_of_sigmaCompact E X
      let c := rationalValues hp (⟨Sᶜ, hs.isClosed.isOpen_compl⟩ : Opens RiemannSphere) γ
      ∀ (b : RiemannSphere) (hb : b ∉ S),
          let A := regularFiberAtlas e hp b (fun x hx ↦ hd x (hx.symm ▸ hb))
          letI := A.chartedSpace
          letI : CompactSpace ↥(p ⁻¹' {b}) :=
            isCompact_iff_compactSpace.mp (hp.continuous.isProperMap.isCompact_preimage isCompact_singleton)
          holomorphicFirstValue hp A.contMDiff_val (b := b) (fun z ↦ z.property) (L γ) =
            rationalToHolomorphic F ↥(p ⁻¹' {b}) 1 (c.val ⟨b, hb⟩) := by
  classical
  let := FiniteDimensional.proper ℂ E
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  let U : Opens RiemannSphere := ⟨Sᶜ, hs.isClosed.isOpen_compl⟩
  let R := rationalFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) U
  let v (γ : R) := (existsUnique_section_rationalFirstSections_sphere hp hs hd e
    hsurj hc hb₁ hb₂ γ).choose
  have hv (γ : R) := (existsUnique_section_rationalFirstSections_sphere hp hs hd e
    hsurj hc hb₁ hb₂ γ).choose_spec
  let A : R →+ moduleCohomology (holomorphicFirstDirectImage hp) 0 := {
    toFun := v
    map_zero' := by
      symm
      apply (hv 0).2
      intro b hb
      simp
    map_add' := by
      intro γ δ
      symm
      apply (hv (γ + δ)).2
      intro b hb
      simpa using congrArg₂ (· + ·) ((hv γ).1 b hb) ((hv δ).1 b hb) }
  refine ⟨A.toRatLinearMap, ?_, ?_⟩
  · intro γ
    exact (hv γ).1
  · intro L hL
    ext γ
    exact (hv γ).2 (L γ) (hL γ)

end ComplexGeometry
