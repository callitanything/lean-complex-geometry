module

import ComplexGeometry.LineBundle.Log.Period.IrrationalTwist
import ComplexGeometry.Fibration.Sphere.Rational.RationalLift
import ComplexGeometry.Fibration.Sphere.Rank.FiberInjection
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.Parallel.RegularRationalSections
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
public import ComplexGeometry.Sheaf.Period.Rational.RationalSectionModule
import ComplexGeometry.LineBundle.Picard.Exponential
import ComplexGeometry.Sheaf.Comparison.Real.RealHolomorphic
import Mathlib.Analysis.Complex.Polynomial.Basic
import ComplexGeometry.Fibration.Sphere.Rational.RationalLinear
import ComplexGeometry.Sheaf.Comparison.Real.IrrationalPeriods

/-!
# Uniform irrational twists over the regular values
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

/-- Nonzero rational sections give classes on the total space whose
irrational twists have infinite order on every fiber over the given open
set. The lift is linear and injective. -/
theorem exists_injective_rationalLift_sphere :
    ∃ L : rationalFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere))
      (⟨Sᶜ, hs.isClosed.isOpen_compl⟩ : Opens RiemannSphere) →ₗ[ℚ]
      holomorphicCohomology E X 1, Injective L ∧
      (∀ γ,
        letI := FiniteDimensional.proper ℂ E
        letI := ChartedSpace.secondCountable_of_sigmaCompact E X
        let c := rationalValues hp (⟨Sᶜ, hs.isClosed.isOpen_compl⟩ : Opens RiemannSphere) γ
        ∀ (b : RiemannSphere) (hb : b ∉ S),
          let A := regularFiberAtlas e hp b (fun x hx ↦ hd x (hx.symm ▸ hb))
          letI := A.chartedSpace
          letI : CompactSpace ↥(p ⁻¹' {b}) :=
            isCompact_iff_compactSpace.mp (hp.continuous.isProperMap.isCompact_preimage isCompact_singleton)
          holomorphicCohomologyPullback A.contMDiff_val 1 (L γ) =
            rationalToHolomorphic F ↥(p ⁻¹' {b}) 1 (c.val ⟨b, hb⟩)) ∧
      ∀ γ, γ ≠ 0 → ∀ (b : RiemannSphere) (hb : b ∉ S),
        let A := regularFiberAtlas e hp b (fun x hx ↦ hd x (hx.symm ▸ hb))
        letI := A.chartedSpace
        letI : CompactSpace ↥(p ⁻¹' {b}) :=
          isCompact_iff_compactSpace.mp (hp.continuous.isProperMap.isCompact_preimage isCompact_singleton)

        holomorphicCohomologyPullback A.contMDiff_val 1 (L γ) ≠ 0 ∧
        ∀ r : ℝ, Irrational r → ∀ n : ℕ, 0 < n →
          (PicardGroup.pullback A.contMDiff_val
            (PicardGroup.exponentialClass ((r : ℂ) • L γ))) ^ n ≠ 1 := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  obtain ⟨L, hL, _⟩ := existsUnique_rationalLift_sphere hp hs hd e hsurj hc hb₁ hb₂
  have hnonzero (γ) (hγ : γ ≠ 0) (b : RiemannSphere) (hb : b ∉ S) :
      (rationalValues hp (⟨Sᶜ, hs.isClosed.isOpen_compl⟩ : Opens RiemannSphere) γ).val ⟨b, hb⟩ ≠ 0 := by
    intro hz
    apply hγ
    apply injective_rationalValue_sphere hp hs hd hsurj b hb
    simpa using hz
  have hLinj : Injective L := by
    intro γ δ hγδ
    obtain ⟨b, hb⟩ := hs.exists_notMem
    let A := regularFiberAtlas e hp b (fun x hx ↦ hd x (hx.symm ▸ hb))
    let : ChartedSpace F ↥(p ⁻¹' {b}) := A.chartedSpace
    let := A.isManifold
    let : CompactSpace ↥(p ⁻¹' {b}) :=
      isCompact_iff_compactSpace.mp (hp.continuous.isProperMap.isCompact_preimage isCompact_singleton)
    let : PreconnectedSpace ↥(p ⁻¹' {b}) := Subtype.preconnectedSpace (hc b (fun x hx ↦ hd x (hx.symm ▸ hb)))
    apply injective_rationalValue_sphere hp hs hd hsurj b hb
    apply injective_rationalToHolomorphic_one F ↥(p ⁻¹' {b})
    rw [← hL γ b hb, ← hL δ b hb, hγδ]
  refine ⟨L, hLinj, hL, ?_⟩
  intro γ hγ b hb
  let A := regularFiberAtlas e hp b (fun x hx ↦ hd x (hx.symm ▸ hb))
  let : ChartedSpace F ↥(p ⁻¹' {b}) := A.chartedSpace
  let := A.isManifold
  let : CompactSpace ↥(p ⁻¹' {b}) :=
    isCompact_iff_compactSpace.mp (hp.continuous.isProperMap.isCompact_preimage isCompact_singleton)
  let : PreconnectedSpace ↥(p ⁻¹' {b}) := Subtype.preconnectedSpace (hc b (fun x hx ↦ hd x (hx.symm ▸ hb)))
  have hv := hnonzero γ hγ b hb
  constructor
  · rw [hL γ b hb]
    intro hz
    apply hv
    apply injective_rationalToHolomorphic_one F ↥(p ⁻¹' {b})
    simpa using hz
  · intro r hr n hn
    rw [← PicardGroup.exponentialClass_pullback, map_smul, hL γ b hb]
    exact PicardGroup.exponentialClass_irrational_pow_ne_one F hr hv hn

end ComplexGeometry
