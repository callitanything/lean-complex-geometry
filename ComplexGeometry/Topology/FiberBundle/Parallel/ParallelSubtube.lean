module

import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelRestriction
import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelExtension
public import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelFiberClasses
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# Simultaneous lifting from a smaller open set with local products
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} {U V : Opens B} (i : V ≤ U) [PathConnectedSpace V]
  (h : HasLocalProducts (p.restrictPreimage V)) (a : V)

include h a in
theorem existsUnique_restriction_of_bijective_pullback {n : ℕ}
    (hs : Bijective (RationalCohomology.pullback
      (inclusionInTube p (U := U) ⟨a.val, i a.property⟩) n))
    (c : parallelFiberClasses p V n) :
    ∃! α : RationalCohomology ↥(p ⁻¹' (U : Set B)) n, ∀ b : V,
      RationalCohomology.pullback (inclusionInTube p (U := U) ⟨b.val, i b.property⟩) n α =
        c.val b := by
  obtain ⟨α, hα⟩ := hs.2 (c.val a)
  let dU : parallelFiberClasses p U n :=
    ⟨restrictToFibers p U n α, restrictToFibers_mem_parallelFiberClasses α⟩
  let d := restrictParallel p i n dU
  have hd : d = c := h.injective_evaluateFiber a n hα
  refine ⟨α, ?_, ?_⟩
  · intro b
    exact congrArg (fun z : parallelFiberClasses p V n ↦ z.val b) hd
  · intro β hβ
    apply hs.1
    exact (hβ a).trans hα.symm

end ComplexGeometry
