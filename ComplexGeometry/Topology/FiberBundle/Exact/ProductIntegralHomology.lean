module

import ComplexGeometry.Topology.FiberBundle.Exact.ProductFundamentalKernel
import ComplexGeometry.Topology.FiberBundle.LocalProduct.ConnectedLocalProducts
import ComplexGeometry.Topology.Homology.DegreeOne.HurewiczExact
import ComplexGeometry.Topology.Homology.DegreeOne.FiniteFirstHomology
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart
public import ComplexGeometry.Topology.Homology.Singular.SingularMap
public import Mathlib.RingTheory.Finiteness.Defs
import ComplexGeometry.Topology.FiberBundle.Exact.LocalProductLoops
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Right exactness on integral first homology for local products
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} (h : HasLocalProducts p) [PathConnectedSpace B] (a : B)
  [PathConnectedSpace ↥(p ⁻¹' {a})]

include h

theorem HasLocalProducts.exact_firstHomology :
    Exact (FirstHomology.map (ContinuousMap.subtypeVal (p ⁻¹' {a}))) (FirstHomology.map p) := by
  let : PathConnectedSpace X := h.pathConnectedSpace a
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥(p ⁻¹' {a}))
  apply exact_firstHomology_of_exact_fundamentalGroup
    (i := ContinuousMap.subtypeVal (p ⁻¹' {a})) (p := p) (y := x) (x := x.val) (b := a)
    rfl x.property ?_ (h.surjective_fundamentalGroup_mapOfEq x)
  intro g
  have hid (k : FundamentalGroup ↥(p ⁻¹' {a}) x) :
      FundamentalGroup.mapOfEq (ContinuousMap.subtypeVal (p ⁻¹' {a})) rfl k =
        FundamentalGroup.map (ContinuousMap.subtypeVal (p ⁻¹' {a})) x k := by
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  constructor
  · intro hg
    obtain ⟨k, hk⟩ := (h.mapOfEq_eq_one_iff x g).mp hg
    exact ⟨k, (hid k).trans hk⟩
  · rintro ⟨k, hk⟩
    apply (h.mapOfEq_eq_one_iff x g).mpr
    exact ⟨k, (hid k).symm.trans hk⟩

include a in
theorem HasLocalProducts.moduleFinite_firstHomology
    [Module.Finite ℤ (FirstHomology ↥(p ⁻¹' {a}))] [Module.Finite ℤ (FirstHomology B)] :
    Module.Finite ℤ (FirstHomology X) := by
  exact moduleFinite_firstHomology_of_exact (h.exact_firstHomology a) (h.surjective_firstHomology a)

end ComplexGeometry
