module

import ComplexGeometry.Fibration.IntegralFrame.RegularIntegralFrame
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeInvariants
import ComplexGeometry.Topology.Cohomology.Rational.RationalCohomologyRank

/-!
# An integral frame makes all rational first cohomology classes invariant
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E D : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hpr : IsProperMap p) (hs : Surjective p) [SecondCountableTopology X]
  {U : Opens B}
  (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

attribute [local instance] push_leftExact push_additive enough has_ext

include hs hd

theorem invariantFiberClasses_eq_top_of_integralFrame
    {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U}
    (h : IsIntegralFrame (⟨p, hp.continuous⟩ : C(X, B)) hpr s t) (a : U) :
    invariantFiberClasses (⟨p, hp.continuous⟩ : C(X, B)) a 1 = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨c, rfl⟩ := surjective_evaluateFiber_of_integralFrame hp hpr hs hd h a x
  exact evaluateFiber_mem_invariant a c

theorem finrank_invariantFiberClasses_of_integralFrame
    {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U}
    (h : IsIntegralFrame (⟨p, hp.continuous⟩ : C(X, B)) hpr s t) (a : U)
    {k : ℕ} (hk : firstBettiNumber ↥(p ⁻¹' {a.val}) = k) :
    Module.finrank ℚ (invariantFiberClasses (⟨p, hp.continuous⟩ : C(X, B)) a 1) = k := by
  have hfinite : firstBettiNumber ↥(p ⁻¹' {a.val}) ≠ ⊤ := by rw [hk]; simp
  let : FiniteDimensional ℚ (RationalCohomology ↥(p ⁻¹' {a.val}) 1) :=
    (finiteDimensional_rationalCohomology_iff _ 1).mpr hfinite
  let : FiniteDimensional ℚ (RationalHomology ↥(p ⁻¹' {a.val}) 1) :=
    (finiteDimensional_rationalHomology_iff _ 1).mpr hfinite
  have hr := bettiNumber_eq_finrank_rationalCohomology ↥(p ⁻¹' {a.val}) 1
  change firstBettiNumber ↥(p ⁻¹' {a.val}) = _ at hr
  rw [hk] at hr
  rw [invariantFiberClasses_eq_top_of_integralFrame hp hpr hs hd h a, finrank_top]
  exact_mod_cast hr.symm

end ComplexGeometry
