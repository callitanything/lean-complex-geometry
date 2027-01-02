module

import ComplexGeometry.Fibration.PuncturedDisc.PuncturedDiscIndex
public import ComplexGeometry.Analysis.HalfPlane.PuncturedDiscPower
import ComplexGeometry.Topology.Covering.Lift.ConnectedCoveringLift
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart
import ComplexGeometry.Fibration.PuncturedDisc.PuncturedDiscLift
import ComplexGeometry.Topology.Covering.Components.FundamentalIndex
import ComplexGeometry.Topology.Covering.Lift.OpenCoveringLift

/-!
# A continuous root with a path connected fiber over a punctured disc
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

namespace UpperDisc

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] {f : C(X,disc)}

/-- The degree is the index of the image of the fundamental group.
The power covering of this degree has the same image by cyclicity. -/
theorem exists_root_of_local_products (hp : IsProperMap f) (ho : IsOpenMap f)
    (hs : Surjective f) (hl : HasLocalProducts f) :
    ∃ (n : ℕ) (hn : 0 < n) (r : C(X,disc)), power hn ∘ r = f ∧
      Surjective r ∧ ∃ y, IsPathConnected (r ⁻¹' {y}) := by
  obtain ⟨x,hx⟩ := hs (proj start)
  let n := (FundamentalGroup.map f x).range.index
  have hn : 0 < n := index_pos_of_proper_open hp ho hx
  obtain ⟨y,hy⟩ := surjective_power hn (f x)
  have : IsCyclic (FundamentalGroup disc (f x)) := hx.symm ▸ cyclic_at_start
  have he : (FundamentalGroup.map f x).range =
      (FundamentalGroup.mapOfEq ⟨power hn,(covering_power hn).continuous⟩ hy).range := by
    rw [IsCyclic.subgroup_eq_iff_index_eq, index_fundamentalGroup_map (covering_power hn) hy,
      card_fiber_power]
  obtain ⟨r,_,hh,hr⟩ := hl.exists_lift_with_pathConnected_fiber (covering_power hn) hy he
  refine ⟨n,hn,r,hh,?_,y,hr⟩
  exact surjective_lift_of_proper_open r.continuous (covering_power hn)
    (by rw [hh]; exact hp) (by rw [hh]; exact ho)

end UpperDisc

end ComplexGeometry
