module

import ComplexGeometry.Topology.Covering.Lift.TransportCoveringLift
import ComplexGeometry.Fibration.PuncturedDisc.PuncturedDiscRoot
public import ComplexGeometry.Analysis.HalfPlane.PuncturedDiscPower
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart
import ComplexGeometry.Fibration.PuncturedDisc.PuncturedDiscLift

/-!
# Connected fibers of a continuous root on the punctured disc
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

namespace UpperDisc

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] {f : C(X,disc)}

theorem exists_root_with_pathConnected_fibers (hp : IsProperMap f) (ho : IsOpenMap f)
    (hs : Surjective f) (hl : HasLocalProducts f) :
    ∃ (n : ℕ) (hn : 0 < n) (r : C(X,disc)), power hn ∘ r = f ∧
      ∀ y, IsPathConnected (r ⁻¹' {y}) := by
  obtain ⟨n,hn,r,he,_,a,ha⟩ := exists_root_of_local_products hp ho hs hl
  let q : C(disc,disc) := ⟨power hn,(covering_power hn).continuous⟩
  have hh : q.comp r = f := ContinuousMap.ext (congrFun he)
  refine ⟨n,hn,r,he,fun y ↦ ?_⟩
  exact isPathConnected_fiber_of_covered_path (q := q) (covering_power hn)
    (by rw [hh]; exact hl) (PathConnectedSpace.somePath a y) ha

end UpperDisc

end ComplexGeometry
