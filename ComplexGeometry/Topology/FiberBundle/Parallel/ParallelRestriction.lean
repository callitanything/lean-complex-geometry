module

import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelEvaluation
public import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelFiberClasses

/-!
# Restricting and extending parallel families
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace RationalCohomology

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {p : C(X, B)} {U : Opens B} {n : ℕ}
  {V : Opens B}

/-- Restrict a parallel family to a smaller open set. -/
def restrictParallel (p : C(X, B)) (hv : V ≤ U) (n : ℕ) :
    parallelFiberClasses p U n →ₗ[ℚ] parallelFiberClasses p V n := by
  refine {
    toFun := fun c ↦ ⟨fun a ↦ c.val (Set.inclusion hv a), ?_⟩
    map_add' := ?_
    map_smul' := ?_ }
  · apply mem_parallelFiberClasses_iff.mpr
    intro a b γ T
    have hh := (mem_parallelFiberClasses_iff.mp c.property)
      (Set.inclusion hv a) (Set.inclusion hv b) (γ.map (continuous_inclusion hv))
    exact hh T
  · intro c d
    rfl
  · intro r c
    rfl

theorem restrictParallel_apply (hv : V ≤ U) (c : parallelFiberClasses p U n) (a : V) :
    (restrictParallel p hv n c).val a = c.val (Set.inclusion hv a) := by
  rfl

/-- An isomorphism on the invariant space at a point gives unique extension
of the entire family. -/
theorem bijective_restrictParallel [T2Space X] [PathConnectedSpace U] [PathConnectedSpace V]
    (hu : HasLocalProducts (p.restrictPreimage U)) (ht : HasLocalProducts (p.restrictPreimage V))
    (hk : ∀ a : U, IsCompact (p ⁻¹' {a.val})) (hv : V ≤ U) (a : V)
    (he : invariantFiberClasses p (Set.inclusion hv a) n = invariantFiberClasses p a n) :
    Bijective (restrictParallel p hv n) := by
  constructor
  · intro c d hcd
    apply hu.injective_evaluateFiber (Set.inclusion hv a) n
    exact congrArg (fun z : parallelFiberClasses p V n ↦ z.val a) hcd
  · intro d
    have hd : evaluateFiber p a n d ∈ invariantFiberClasses p (Set.inclusion hv a) n := by
      rw [he]
      exact evaluateFiber_mem_invariant a d
    obtain ⟨c, hc⟩ := (hu.range_evaluateFiber hk (Set.inclusion hv a) n).symm ▸ hd
    refine ⟨c, ?_⟩
    apply ht.injective_evaluateFiber a n
    exact hc

end ComplexGeometry
