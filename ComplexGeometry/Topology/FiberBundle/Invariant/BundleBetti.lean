module

import ComplexGeometry.Topology.FiberBundle.Invariant.InvariantSequence
import ComplexGeometry.Topology.Cohomology.Rational.RationalCohomologyRank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import ComplexGeometry.Topology.FiberBundle.Invariant.InvariantCohomology
public import ComplexGeometry.Topology.Plane.PlaneCover

/-!
# Counting invariant periods over a base covered by two planes
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

namespace HasLocalProducts

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} {a : B} [T2Space X] [CompactSpace ↥(p ⁻¹' {a})]
  (h : HasLocalProducts p) (D : PlaneCover a)
  [PathConnectedSpace ↥(p ⁻¹' {a})]

include D

/-- The first Betti number splits into the base contribution and the invariant
part of fiber cohomology. The dimensions are allowed to be infinite. -/
theorem firstBettiNumber_eq_add_invariant :
    firstBettiNumber X = firstBettiNumber B +
      Cardinal.toENat (Module.rank ℚ (h.invariantCohomology a 1)) := by
  have hr := LinearMap.rank_range_add_rank_ker
    (RationalCohomology.pullback (ContinuousMap.subtypeVal (p ⁻¹' {a})) 1)
  rw [h.range_restriction_eq_invariantCohomology D, h.ker_restriction_eq_range D,
    rank_range_of_injective _ (h.injective_pullback D)] at hr
  have hh := congrArg Cardinal.toENat hr
  simp only [map_add] at hh
  change bettiNumber X 1 = bettiNumber B 1 + _
  rw [bettiNumber_eq_rank_rationalCohomology, bettiNumber_eq_rank_rationalCohomology]
  rw [← hh, add_comm]

theorem finiteDimensional_invariantCohomology (hx : firstBettiNumber X ≠ ⊤) :
    FiniteDimensional ℚ (h.invariantCohomology a 1) := by
  have hi : Cardinal.toENat (Module.rank ℚ (h.invariantCohomology a 1)) ≠ ⊤ := by
    intro ht
    have hh := h.firstBettiNumber_eq_add_invariant D
    rw [ht, add_top] at hh
    exact hx hh
  exact Module.rank_lt_aleph0_iff.mp (Cardinal.toENat_ne_top.mp hi)

theorem firstBettiNumber_eq_add_finrank_invariant (hx : firstBettiNumber X ≠ ⊤) :
    firstBettiNumber X = firstBettiNumber B +
      (Module.finrank ℚ (h.invariantCohomology a 1) : ℕ∞) := by
  let : FiniteDimensional ℚ (h.invariantCohomology a 1) :=
    h.finiteDimensional_invariantCohomology D hx
  rw [h.firstBettiNumber_eq_add_invariant D, ← Module.finrank_eq_rank, Cardinal.toENat_nat]

end HasLocalProducts

end ComplexGeometry
