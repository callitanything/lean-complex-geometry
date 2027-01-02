module

public import ComplexGeometry.Sheaf.Module.Coordinates.TupleValue
import ComplexGeometry.Sheaf.Module.Coordinates.TupleRestriction

/-!
# Transition formula for the coordinates of a section at a point
-/

public section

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

theorem IsFreeTuple.value_self [DecidableEq I] (h : IsFreeTuple s) (hx : x ∈ U) (j i : I) :
    h.value (s j) x i = if i = j then 1 else 0 := by
  rw [h.value_eq (s j) le_rfl le_rfl hx i, h.coeff_self]
  split_ifs <;> simp_all

theorem IsFreeTuple.value_change (h : IsFreeTuple s) (t : onOpen N V)
    {J : Type} [Fintype J] {u : J → onOpen N Z} (k : IsFreeTuple u)
    (hU : x ∈ U) (hZ : x ∈ Z) (hV : x ∈ V) (j : J) :
    k.value t x j = ∑ i, k.value (s i) x j * h.value t x i := by
  classical
  let W : Opens X := (V ⊓ U) ⊓ Z
  have hx : x ∈ W := ⟨⟨hV, hU⟩, hZ⟩
  let v : W ≤ V := inf_le_left.trans inf_le_left
  let e : W ≤ U := inf_le_left.trans inf_le_right
  let d : W ≤ Z := inf_le_right
  rw [k.value_eq t v d hx j]
  have hc := h.coeff_change e k d (HolomorphicModule.restrict N v t) j
  have hv (i : I) := h.value_eq t v e hx i
  have hu (i : I) := k.value_eq (s i) e d hx j
  let ev : HolomorphicFunction E W →+ ℂ :=
    { toFun := fun f ↦ f ⟨x, hx⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have he := congrArg ev hc
  change ev _ = ev _ at he
  rw [map_sum] at he
  change _ = ∑ i, (k.coeff d (HolomorphicModule.restrict N e (s i)) j ⟨x, hx⟩) *
    (h.coeff e (HolomorphicModule.restrict N v t) i ⟨x, hx⟩) at he
  change ((k.coeff d (HolomorphicModule.restrict N v t) j) ⟨x, hx⟩) = _ at he
  rw [he]
  exact Finset.sum_congr rfl (fun i _ ↦ by rw [← hu i, ← hv i])

end HolomorphicModule

end ComplexGeometry
