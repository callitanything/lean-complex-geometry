module

import ComplexGeometry.Topology.Covering.Lift.OpenCoveringLift
public import ComplexGeometry.Topology.Winding.DiscWinding
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import ComplexGeometry.Fibration.PuncturedDisc.PuncturedDiscLift
import ComplexGeometry.Topology.Covering.Components.FundamentalIndex

/-!
# Finite index of a proper open map to a punctured disc
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

namespace UpperDisc

theorem cyclic_at_start : IsCyclic (FundamentalGroup disc (proj start)) := by
  refine ⟨generator, fun a ↦ ?_⟩
  obtain ⟨n,hn⟩ := exists_zpow_generator a
  exact ⟨n,hn.symm⟩

theorem infinite_fiber_proj (x : upper) : Infinite {z : upper // proj z = proj x} := by
  let y (n : ℤ) : upper := ⟨x.val + n, show 0 < (x.val + n).im by
    simpa using (show 0 < x.val.im from x.property)⟩
  let g : ℤ → {z : upper // proj z = proj x} :=
    fun n ↦ ⟨y n, ((proj_eq_iff x (y n)).mpr ⟨n,rfl⟩).symm⟩
  apply Infinite.of_injective g
  intro i j h
  have he : x.val + i = x.val + j := congrArg (fun z ↦ z.val.val) h
  exact_mod_cast add_left_cancel he

/-- Index zero would permit a lift through the exponential covering. -/
theorem index_pos_of_proper_open {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] {p : C(X,disc)} (hp : IsProperMap p) (ho : IsOpenMap p)
    {x : X} (hx : p x = proj start) :
    0 < (FundamentalGroup.map p x).range.index := by
  have : IsCyclic (FundamentalGroup disc (p x)) := hx.symm ▸ cyclic_at_start
  let := infinite_fiber_proj start
  have hi : Infinite {z : upper // proj z = p x} := by rwa [hx]
  apply Nat.pos_of_ne_zero
  intro h
  have he : (FundamentalGroup.map p x).range =
      (FundamentalGroup.mapOfEq ⟨proj,covering.continuous⟩ hx.symm).range := by
    rw [IsCyclic.subgroup_eq_iff_index_eq, index_fundamentalGroup_map covering hx.symm,
      Nat.card_eq_zero_of_infinite, h]
  have := finite_fiber_of_fundamentalGroup_range_le hp ho covering hx.symm he.le
  exact hi.false

end UpperDisc

end ComplexGeometry
