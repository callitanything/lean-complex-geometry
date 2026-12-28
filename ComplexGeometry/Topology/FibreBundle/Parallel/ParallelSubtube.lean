module

public import ComplexGeometry.Topology.FibreBundle.Parallel.ParallelRestriction
public import ComplexGeometry.Topology.FibreBundle.Parallel.ParallelExtension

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
    (c : parallelFibreClasses p V n) :
    ∃! α : RationalCohomology ↥(p ⁻¹' (U : Set B)) n, ∀ b : V,
      RationalCohomology.pullback (inclusionInTube p (U := U) ⟨b.val, i b.property⟩) n α =
        c.val b := by
  obtain ⟨α, hα⟩ := hs.2 (c.val a)
  let dU : parallelFibreClasses p U n :=
    ⟨restrictToFibres p U n α, restrictToFibres_mem_parallelFibreClasses α⟩
  let d := restrictParallel p i n dU
  have hd : d = c := h.injective_evaluateFibre a n hα
  refine ⟨α, ?_, ?_⟩
  · intro b
    exact congrArg (fun z : parallelFibreClasses p V n ↦ z.val b) hd
  · intro β hβ
    apply hs.1
    exact (hβ a).trans hα.symm

end ComplexGeometry
