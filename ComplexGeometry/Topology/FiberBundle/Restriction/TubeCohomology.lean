module

public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeInvariants
import ComplexGeometry.Topology.FiberBundle.Invariant.BundleBetti
public import ComplexGeometry.Topology.Plane.PlaneCover
import ComplexGeometry.Topology.FiberBundle.Invariant.InvariantSequence

/-!
# The exact sequence and Betti count on an open tube
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} {U : Opens B} {a b : U} {γ : Path a b}

open RationalCohomology

/-- Include an original fiber in the inverse image of an open subset. -/
def inclusionInTube (p : C(X, B)) {U : Opens B} (a : U) :
    C(↥(p ⁻¹' {a.val}), ↥(p ⁻¹' (U : Set B))) :=
  (ContinuousMap.subtypeVal (p.restrictPreimage U ⁻¹' {a})).comp
    (tubeFiberHomeomorph p.continuous a).toContinuousMap

namespace HasLocalProducts

set_option backward.isDefEq.respectTransparency false

variable [T2Space X] (h : HasLocalProducts (p.restrictPreimage U))

/-- Identifying the two fibers preserves the invariant subspaces in every degree. -/
theorem finrank_invariantFiberClasses (n : ℕ) [CompactSpace ↥(p.restrictPreimage U ⁻¹' {a})] :
    Module.finrank ℚ (invariantFiberClasses p a n) =
      Module.finrank ℚ (h.invariantCohomology a n) := by
  let e := homeomorphPullback (tubeFiberHomeomorph p.continuous a) n
  let e' : h.invariantCohomology a n ≃ₗ[ℚ] invariantFiberClasses p a n := {
    toFun := fun x ↦ ⟨e x.val, (h.mem_invariantCohomology_iff_tube).mp x.property⟩
    invFun := fun x ↦ ⟨e.symm x.val, (h.mem_invariantCohomology_iff_tube).mpr (by
      change e (e.symm x.val) ∈ invariantFiberClasses p a n
      rw [e.apply_symm_apply]
      exact x.property)⟩
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.val)
    map_add' := fun x y ↦ Subtype.ext (map_add e x.val y.val)
    map_smul' := fun r x ↦ Subtype.ext (map_smul e r x.val) }
  exact e'.finrank_eq.symm

variable [CompactSpace ↥(p ⁻¹' {a.val})]

include h

theorem range_restriction_tube (D : PlaneCover a) :
    LinearMap.range (pullback (inclusionInTube p a) 1) = invariantFiberClasses p a 1 := by
  let e := tubeFiberHomeomorph p.continuous a
  let : CompactSpace ↥(p.restrictPreimage U ⁻¹' {a}) := e.compactSpace
  have hr := h.range_restriction_eq_invariantCohomology D
  ext α
  constructor
  · rintro ⟨β, hβ⟩
    have hm : pullback (ContinuousMap.subtypeVal (p.restrictPreimage U ⁻¹' {a})) 1 β ∈
        h.invariantCohomology a 1 := hr ▸ ⟨β, rfl⟩
    have hh := (h.mem_invariantCohomology_iff_tube).mp hm
    rw [← hβ]
    change pullback ((ContinuousMap.subtypeVal (p.restrictPreimage U ⁻¹' {a})).comp
      e.toContinuousMap) 1 β ∈ _
    rw [← pullback_comp_apply]
    exact hh
  · intro hα
    let E := homeomorphPullback e 1
    have hm : E.symm α ∈ h.invariantCohomology a 1 := by
      apply (h.mem_invariantCohomology_iff_tube).mpr
      change E (E.symm α) ∈ invariantFiberClasses p a 1
      rw [E.apply_symm_apply]
      exact hα
    obtain ⟨β, hβ⟩ := hr.symm ▸ hm
    refine ⟨β, ?_⟩
    change pullback ((ContinuousMap.subtypeVal (p.restrictPreimage U ⁻¹' {a})).comp
      e.toContinuousMap) 1 β = α
    rw [← pullback_comp_apply, hβ]
    exact E.apply_symm_apply α

theorem firstBettiNumber_tube (D : PlaneCover a) [PathConnectedSpace ↥(p ⁻¹' {a.val})]
    (hx : firstBettiNumber ↥(p ⁻¹' (U : Set B)) ≠ ⊤) :
    firstBettiNumber ↥(p ⁻¹' (U : Set B)) = firstBettiNumber U +
      (Module.finrank ℚ (invariantFiberClasses p a 1) : ℕ∞) := by
  let e := tubeFiberHomeomorph p.continuous a
  let : CompactSpace ↥(p.restrictPreimage U ⁻¹' {a}) := e.compactSpace
  let : PathConnectedSpace ↥(p.restrictPreimage U ⁻¹' {a}) := e.pathConnectedSpace
  rw [h.firstBettiNumber_eq_add_finrank_invariant D hx, h.finrank_invariantFiberClasses]
  rfl

end HasLocalProducts

end ComplexGeometry
