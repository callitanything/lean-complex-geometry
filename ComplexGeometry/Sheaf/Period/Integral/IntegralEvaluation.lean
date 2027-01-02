module

import ComplexGeometry.Sheaf.Period.Integral.IntegralParallel
import ComplexGeometry.Topology.Cohomology.Integral.IntegralPeriodMultiple
public import ComplexGeometry.Sheaf.Period.Integral.IntegralFirstSections
public import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelFiberClasses

/-!
# Rational parallel classes from integral sections generating one fiber
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

open DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [StronglyLocallyContractibleSpace X]
  (p : C(X, B)) (hp : IsProperMap p) {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

variable (hF : ∀ b : U, LocallyContractibleSpace ↥(p ⁻¹' {b.val}))

include hF in
theorem surjective_evaluateFiber_of_integralFirstValue (a : U)
    [Module.Finite ℤ (IntegralHomology ↥(p ⁻¹' {a.val}) 1)]
    (hs : Function.Surjective (integralFirstValue p hp a.val a.property)) :
    Function.Surjective (evaluateFiber p a 1) := by
  let F := ↥(p ⁻¹' {a.val})
  let : CompactSpace F := isCompact_iff_compactSpace.mp (hp.isCompact_preimage isCompact_singleton)
  intro α
  obtain ⟨n, hn, z, hz⟩ := Singular.exists_integral_multiple F α
  let E := SingularEdge.sheaf (X := TopCat.of F) (hF a) ℤ 1
  obtain ⟨s, hs'⟩ := hs (E.symm z)
  let c : parallelFiberClasses p U 1 :=
    ⟨fun b ↦ rationalizedIntegralValue p hp hF b s, rationalizedIntegralValue_parallel p hp hF s⟩
  have hc : evaluateFiber p a 1 c = (n : ℚ) • α := by
    change Singular.withRationalCoefficients F 1
      (E (integralFirstValue p hp a.val a.property s)) = _
    rw [hs', E.apply_symm_apply]
    exact hz
  refine ⟨(n : ℚ)⁻¹ • c, ?_⟩
  rw [map_smul, hc, smul_smul, inv_mul_cancel₀, one_smul]
  exact_mod_cast (Nat.ne_of_gt hn)

end ComplexGeometry
