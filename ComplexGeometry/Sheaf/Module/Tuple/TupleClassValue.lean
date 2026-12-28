module

public import ComplexGeometry.Sheaf.Module.Coordinates.TupleValue
public import ComplexGeometry.Sheaf.Cohomology.CohomologyZero

/-!
# Pointwise linear coordinates of global classes in a local frame
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V W Z : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

set_option backward.isDefEq.respectTransparency false in
theorem IsFreeTuple.value_class_add (h : IsFreeTuple s) (x : X)
    (v w : moduleCohomology N 0) :
    h.value (moduleCohomologyZero N (v + w)) x =
      h.value (moduleCohomologyZero N v) x + h.value (moduleCohomologyZero N w) x := by
  classical
  funext i
  simp only [Pi.add_apply]
  by_cases hx : x ∈ U
  · rw [h.value_eq _ le_top le_rfl hx i, h.value_eq _ le_top le_rfl hx i,
      h.value_eq _ le_top le_rfl hx i, map_add, map_add, map_add]
    rfl
  · simp [IsFreeTuple.value, hx]

set_option backward.isDefEq.respectTransparency false in
theorem IsFreeTuple.value_class_smul (h : IsFreeTuple s) (x : X)
    (c : ℂ) (v : moduleCohomology N 0) :
    h.value (moduleCohomologyZero N (c • v)) x =
      c • h.value (moduleCohomologyZero N v) x := by
  classical
  funext i
  simp only [Pi.smul_apply]
  by_cases hx : x ∈ U
  · rw [h.value_eq _ le_top le_rfl hx i, h.value_eq _ le_top le_rfl hx i,
      moduleCohomologyZero_smul, scalarEnd_app, map_smulₛₗ, map_smul]
    rfl
  · simp [IsFreeTuple.value, hx]

/-- Coordinates of a global class, extended by zero off the frame open. -/
def IsFreeTuple.classValue (h : IsFreeTuple s) (x : X) :
    moduleCohomology N 0 →ₗ[ℂ] (I → ℂ) where
  toFun v := h.value (moduleCohomologyZero N v) x
  map_add' := h.value_class_add x
  map_smul' := h.value_class_smul x

end HolomorphicModule

end ComplexGeometry
