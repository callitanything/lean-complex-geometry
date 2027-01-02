module

import ComplexGeometry.Topology.Covering.Components.VerticalPathCriterion
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Homotopy.Lifting

/-!
# Path connectedness of the fiber of a lift to a covering
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
  [PathConnectedSpace X]

/-- The reverse inclusion to the usual lifting criterion gives
connectedness upstairs when the composite has local products. -/
theorem isPathConnected_fiber_of_covering_lift (r : C(X,Y)) (q : C(Y,B))
    (hq : IsCoveringMap q) (hp : HasLocalProducts (q.comp r)) (x : X)
    (hl : (FundamentalGroup.map q (r x)).range ≤
      (FundamentalGroup.map (q.comp r) x).range) :
    IsPathConnected (r ⁻¹' {r x}) := by
  refine ⟨x,rfl,?_⟩
  intro y hy
  change r y = r x at hy
  let γ := PathConnectedSpace.somePath x y
  let δ := (γ.map r.continuous).cast rfl hy.symm
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)
  have he : q.comp r y = q.comp r x := congrArg q hy
  have hh := hp.joinedIn_of_projected_path_mem_range γ he
    (hl ⟨g, rfl⟩)
  obtain ⟨ω,hω⟩ := hh
  refine ⟨ω,fun t ↦ ?_⟩
  have heq := hq.const_of_comp (r.continuous.comp ω.continuous)
    (fun i j ↦ (show q (r (ω i)) = q (r x) from hω i).trans
      (show q (r (ω j)) = q (r x) from hω j).symm) t 0
  exact heq.trans (congrArg r ω.source)

theorem HasLocalProducts.exists_lift_with_pathConnected_fiber [LocallyPathConnectedSpace X]
    {p : C(X,B)} (hp : HasLocalProducts p)
    {q : Y → B} (hq : IsCoveringMap q) {x : X} {y : Y} (he : q y = p x)
    (hl : (FundamentalGroup.map p x).range =
      (FundamentalGroup.mapOfEq ⟨q,hq.continuous⟩ he).range) :
    ∃ r : C(X,Y), r x = y ∧ q ∘ r = p ∧ IsPathConnected (r ⁻¹' {y}) := by
  obtain ⟨r,⟨hr,hh⟩,_⟩ := hq.existsUnique_continuousMap_lifts_of_range_le he hl.le
  refine ⟨r,hr,hh,?_⟩
  let Q : C(Y,B) := ⟨q,hq.continuous⟩
  have heq : p = Q.comp r := ContinuousMap.ext (congrFun hh.symm)
  subst p y
  refine isPathConnected_fiber_of_covering_lift r Q hq hp x ?_
  rw [hl]
  intro g hg
  obtain ⟨a,rfl⟩ := hg
  refine ⟨a,?_⟩
  rw [FundamentalGroup.mapOfEq_apply]
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.cast_rfl_rfl _)

end ComplexGeometry
