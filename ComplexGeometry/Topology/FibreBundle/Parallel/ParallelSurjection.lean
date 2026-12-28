module

public import ComplexGeometry.Topology.FibreBundle.Restriction.TubeCohomology
public import ComplexGeometry.Topology.FibreBundle.Parallel.ParallelFibreClasses

/-!
# Extension to the tube of arbitrary values of parallel classes in degree one
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} {U : Opens B} [T2Space X]

theorem surjective_rationalPullback_of_evaluateFibre
    (a : U) [CompactSpace ↥(p ⁻¹' {a.val})]
    (h : HasLocalProducts (p.restrictPreimage U)) (D : PlaneCover a)
    (hs : Surjective (evaluateFibre p a 1)) :
    Surjective (RationalCohomology.pullback (inclusionInTube p a) 1) := by
  intro x
  obtain ⟨c, rfl⟩ := hs x
  have hinv := evaluateFibre_mem_invariant a c
  rw [← h.range_restriction_tube D] at hinv
  exact hinv

end ComplexGeometry
