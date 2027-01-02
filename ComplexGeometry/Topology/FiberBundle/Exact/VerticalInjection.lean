module

import ComplexGeometry.Algebra.AbelianGroup.ProjectionOnKernel
import ComplexGeometry.Topology.Homotopy.HomotopicMaps
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap

/-!
# Injectivity of a vertical map survives killing a class projecting nontrivially
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {F X Y B : Type} [TopologicalSpace F] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace B]

theorem RationalHomology.injective_vertical_comp
    {i : C(F, X)} {j : C(X, Y)} {p : C(X, B)} {z : RationalHomology X 1}
    (hi : Injective (map i 1))
    (hk : LinearMap.ker (map j 1) = Submodule.span ℚ {z})
    (hz : map p 1 z ≠ 0) (b : B) (hb : p.comp i = ContinuousMap.const F b) :
    Injective (map (j.comp i) 1) := by
  intro x y hxy
  apply hi
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply eq_zero_of_ker_eq_span hk hz
  · rw [map_comp_apply, map_sub, hxy, sub_self]
  · rw [map_comp_apply, hb, map_const_one, LinearMap.zero_apply]

end ComplexGeometry
