module

public import ComplexGeometry.Topology.FibreBundle.Restriction.TubeCohomology
public import ComplexGeometry.Topology.Homotopy.HomotopicMaps

/-!
# Lifting an injective fibre class through nested tubes
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace

variable {M B : Type} [TopologicalSpace M] [TopologicalSpace B]
  (p : C(M, B)) {U W : Opens B} (e : W ≤ U) (a : W)

theorem exists_vertical_lift_of_injective_inclusionInTube
    (h : Injective (RationalHomology.map (inclusionInTube p a) 1)) :
    let V := Opens.comap (ContinuousMap.subtypeVal (U : Set B)) W
    let q := p.restrictPreimage U
    ∃ i : C(↥(p ⁻¹' {a.val}), ↥(q ⁻¹' (V : Set U))),
      Injective (RationalHomology.map i 1) ∧
      (ContinuousMap.subtypeVal (q ⁻¹' (V : Set U))).comp i =
        inclusionInTube p (U := U) ⟨a.val, e a.property⟩ ∧
      (q.restrictPreimage V).comp i =
        ContinuousMap.const _ (⟨⟨a.val, e a.property⟩, a.property⟩ : V) := by
  let V := Opens.comap (ContinuousMap.subtypeVal (U : Set B)) W
  let q := p.restrictPreimage U
  let i : C(↥(p ⁻¹' {a.val}), ↥(q ⁻¹' (V : Set U))) := {
    toFun := fun x ↦ ⟨⟨x.val, e (by
      rw [show p x.val = a.val from x.property]
      exact a.property)⟩, by
        change p x.val ∈ W
        rw [show p x.val = a.val from x.property]
        exact a.property⟩
    continuous_toFun := by fun_prop }
  let r : C(↥(q ⁻¹' (V : Set U)), ↥(p ⁻¹' (W : Set B))) := {
    toFun := fun x ↦ ⟨x.val.val, x.property⟩
    continuous_toFun := by fun_prop }
  have hr : r.comp i = inclusionInTube p a := by
    ext x
    rfl
  refine ⟨i, ?_, ?_, ?_⟩
  · intro x y hxy
    apply h
    rw [← hr, ← RationalHomology.map_comp_apply, ← RationalHomology.map_comp_apply, hxy]
  · ext x
    rfl
  · ext x
    exact x.property

end ComplexGeometry
