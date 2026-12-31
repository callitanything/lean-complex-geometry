module

public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeInvariants
public import ComplexGeometry.Topology.Cohomology.Rational.RationalCohomologyRank

/-!
# Bound on the first invariant cohomology of a fiber
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  (p : C(X, B)) {U : Opens B} (a : U)

/-- A rank bound for the fixed part using the first Betti number of a fiber. -/
theorem finrank_invariantFiberClasses_le {k : ℕ}
    (hk : firstBettiNumber ↥(p ⁻¹' {a.val}) ≤ k) :
    Module.finrank ℚ (invariantFiberClasses p a 1) ≤ k := by
  let F := ↥(p ⁻¹' {a.val})
  have hfinite : firstBettiNumber F ≠ ⊤ := ne_top_of_le_ne_top (by simp) hk
  let : FiniteDimensional ℚ (RationalHomology F 1) :=
    (finiteDimensional_rationalHomology_iff F 1).mpr hfinite
  let : FiniteDimensional ℚ (RationalCohomology F 1) :=
    (finiteDimensional_rationalCohomology_iff F 1).mpr hfinite
  have hr : Module.finrank ℚ (RationalCohomology F 1) ≤ k := by
    have hh := (bettiNumber_eq_finrank_rationalCohomology F 1).symm.le.trans hk
    exact_mod_cast hh
  exact (invariantFiberClasses p a 1).finrank_le.trans hr

end ComplexGeometry
