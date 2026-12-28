module

public import ComplexGeometry.Topology.FibreBundle.Parallel.ParallelFibreClasses
public import ComplexGeometry.Topology.FibreBundle.Restriction.TubeCohomology

/-!
# Simultaneous realization of a parallel family by one degree-one class
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace RationalCohomology

set_option backward.isDefEq.respectTransparency false

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {p : C(X, B)} {U : Opens B} {n : ℕ}

/-- Restrict a class on the total space over an open set to all its fibres. -/
def restrictToFibres (p : C(X, B)) (U : Opens B) (n : ℕ) :
    RationalCohomology ↥(p ⁻¹' (U : Set B)) n →ₗ[ℚ]
      (∀ a : U, RationalCohomology ↥(p ⁻¹' {a.val}) n) :=
  LinearMap.pi fun a ↦ pullback (inclusionInTube p a) n

theorem restrictToFibres_mem_parallelFibreClasses
    (α : RationalCohomology ↥(p ⁻¹' (U : Set B)) n) :
    restrictToFibres p U n α ∈ parallelFibreClasses p U n := by
  apply mem_parallelFibreClasses_iff.mpr
  intro a b γ T
  obtain ⟨S, hS⟩ := T.exists_in_tube
  have hh := pullback_eq_of_homotopic S.homotopic_inclusion n
  change pullback T.last n (pullback (inclusionInTube p b) n α) =
    pullback (inclusionInTube p a) n α
  simp only [inclusionInTube, pullback_comp_apply]
  rw [ContinuousMap.comp_assoc, ← hS, ← ContinuousMap.comp_assoc,
    ← pullback_comp_apply, ← DFunLike.congr_fun hh α, pullback_comp_apply]

/-- A single rational class on the tube realizes all the prescribed values. -/
theorem HasLocalProducts.range_restrictToFibres [T2Space X]
    (h : HasLocalProducts (p.restrictPreimage U)) {a : U}
    [CompactSpace ↥(p ⁻¹' {a.val})] (D : PlaneCover a) :
    LinearMap.range (restrictToFibres p U 1) = parallelFibreClasses p U 1 := by
  let : PathConnectedSpace U := D.pathConnectedSpace
  ext c
  constructor
  · rintro ⟨α, rfl⟩
    exact restrictToFibres_mem_parallelFibreClasses α
  · intro hc
    let c' : parallelFibreClasses p U 1 := ⟨c, hc⟩
    have hi := evaluateFibre_mem_invariant a c'
    obtain ⟨α, hα⟩ := (h.range_restriction_tube D).symm ▸ hi
    refine ⟨α, ?_⟩
    let d : parallelFibreClasses p U 1 :=
      ⟨restrictToFibres p U 1 α, restrictToFibres_mem_parallelFibreClasses α⟩
    have hd : d = c' := h.injective_evaluateFibre a 1 hα
    exact congrArg Subtype.val hd

end ComplexGeometry
