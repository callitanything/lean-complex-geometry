module

import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import ComplexGeometry.Topology.Cohomology.Rational.RationalComparison

/-!
# Betti numbers and the extended rank of rational cohomology
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

/-- Finiteness of the Betti number detects finite dimensionality. -/
theorem finiteDimensional_rationalHomology_iff (X : Type) [TopologicalSpace X] (n : ℕ) :
    FiniteDimensional ℚ (RationalHomology X n) ↔ bettiNumber X n ≠ ⊤ := by
  rw [bettiNumber_eq_rank_rational, Cardinal.toENat_ne_top, Module.rank_lt_aleph0_iff]

/-- The equality for extended natural numbers also holds in infinite dimension. -/
theorem bettiNumber_eq_rank_rationalCohomology (X : Type) [TopologicalSpace X] (n : ℕ) :
    bettiNumber X n = Cardinal.toENat (Module.rank ℚ (RationalCohomology X n)) := by
  have hfinite : FiniteDimensional ℚ (RationalCohomology X n) ↔
      FiniteDimensional ℚ (RationalHomology X n) :=
    (Module.Finite.equiv_iff (RationalCohomology.periods X n)).trans (Module.finite_dual_iff ℚ)
  by_cases hh : FiniteDimensional ℚ (RationalHomology X n)
  · let : FiniteDimensional ℚ (RationalHomology X n) := hh
    let : FiniteDimensional ℚ (RationalCohomology X n) := hfinite.mpr hh
    rw [bettiNumber_eq_finrank_rationalCohomology, ← Module.finrank_eq_rank,
      Cardinal.toENat_nat]
  · have htop : bettiNumber X n = ⊤ := by
      apply not_ne_iff.mp
      intro hb
      exact hh ((finiteDimensional_rationalHomology_iff X n).mpr hb)
    rw [htop, eq_comm, Cardinal.toENat_eq_top]
    apply le_of_not_gt
    intro hr
    exact hh (hfinite.mp (Module.rank_lt_aleph0_iff.mp hr))

theorem finiteDimensional_rationalCohomology_iff (X : Type) [TopologicalSpace X] (n : ℕ) :
    FiniteDimensional ℚ (RationalCohomology X n) ↔ bettiNumber X n ≠ ⊤ := by
  rw [bettiNumber_eq_rank_rationalCohomology, Cardinal.toENat_ne_top,
    Module.rank_lt_aleph0_iff]

end ComplexGeometry
