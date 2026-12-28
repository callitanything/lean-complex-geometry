module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Product

/-!
# Simple connectivity of a product
-/

public section

namespace ComplexGeometry

open Path.Homotopic

theorem simplyConnectedSpace_prod (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] : SimplyConnectedSpace (X × Y) := by
  apply simply_connected_iff_paths_homotopic.mpr
  refine ⟨inferInstance, ?_⟩
  rintro ⟨x, y⟩ ⟨z, w⟩
  constructor
  intro p q
  exact (prod_projLeft_projRight p).symm.trans ((congrArg₂ prod
    (Subsingleton.elim (projLeft p) (projLeft q))
    (Subsingleton.elim (projRight p) (projRight q))).trans (prod_projLeft_projRight q))

end ComplexGeometry
