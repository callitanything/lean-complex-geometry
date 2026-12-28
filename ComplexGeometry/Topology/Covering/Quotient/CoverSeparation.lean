module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Separation of the total space of a covering
-/

public section

open Set Filter
open scoped Topology

namespace ComplexGeometry

theorem t2Space_of_coveringMap {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [T2Space X] {p : T → X} (hp : IsCoveringMap p) : T2Space T := by
  apply t2_iff_nhds.mpr
  intro x y h
  have he : p x = p y := tendsto_nhds_unique' h
    (hp.continuous.continuousAt.tendsto.mono_left inf_le_left)
    (hp.continuous.continuousAt.tendsto.mono_left inf_le_right)
  let : Nonempty (p ⁻¹' {p x}) := ⟨⟨x,rfl⟩⟩
  let : DiscreteTopology (p ⁻¹' {p x}) := (hp (p x)).discreteTopology_fiber
  let e := (hp (p x)).toTrivialization
  have hx : x ∈ e.source := e.mem_source.mpr (hp (p x)).mem_toTrivialization_baseSet
  have hy : y ∈ e.source := e.mem_source.mpr (he ▸ e.mem_source.mp hx)
  apply e.toOpenPartialHomeomorph.injOn hx hy
  exact tendsto_nhds_unique' h
    ((e.toOpenPartialHomeomorph.continuousAt hx).tendsto.mono_left inf_le_left)
    ((e.toOpenPartialHomeomorph.continuousAt hy).tendsto.mono_left inf_le_right)

end ComplexGeometry
