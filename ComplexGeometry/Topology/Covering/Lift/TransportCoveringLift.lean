module

import ComplexGeometry.Topology.Covering.Lift.LiftPathHomotopy
public import Mathlib.Topology.Covering.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Transport of a connected fiber in a lift through a covering
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
  {r : C(X,Y)} {q : C(Y,B)} {a b : Y}

/-- Transport for the composite respects the smaller fibers of the lift.
It suffices to know that transport is onto at the endpoint. -/
theorem isPathConnected_fiber_of_covered_path (hq : IsCoveringMap q)
    (hp : HasLocalProducts (q.comp r)) (γ : Path a b)
    (ha : IsPathConnected (r ⁻¹' {a})) : IsPathConnected (r ⁻¹' {b}) := by
  let T := (hp.nonempty_fiberPathLift (γ.map q.continuous)).some
  let A := ↥(r ⁻¹' {a})
  let D := ↥(q.comp r ⁻¹' {q a})
  let i : A → D := fun x ↦ ⟨x.val,congrArg q (show r x.val = a from x.property)⟩
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  have hl (x : D) : Continuous (fun t ↦ r (T.lift (t,x))) :=
    r.continuous.comp (T.lift.continuous.comp (continuous_id.prodMk continuous_const))
  have he (x : D) : q ∘ (fun t ↦ r (T.lift (t,x))) = q ∘ γ := funext fun t ↦ T.over t x
  let g : A → X := fun x ↦ T.lift (1,i x)
  have hg : Continuous g := T.lift.continuous.comp (continuous_const.prodMk hi)
  have heq : range g = r ⁻¹' {b} := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      have hx : r (T.lift (0,i x)) = γ 0 := by
        rw [T.start,γ.source]
        exact x.property
      exact (congrFun (hq.eq_of_comp_eq (hl (i x)) γ.continuous (he (i x)) 0 hx) 1).trans γ.target
    · intro hz
      have hz' : z ∈ q.comp r ⁻¹' {(γ.map q.continuous) 1} := by
        rw [Path.target]
        exact congrArg q (show r z = b from hz)
      obtain ⟨x,_,hx⟩ := (T.bij 1).2.2 hz'
      have ht : r (T.lift (1,x)) = γ 1 := (congrArg r hx).trans
        ((show r z = b from hz).trans γ.target.symm)
      have h0 := congrFun (hq.eq_of_comp_eq (hl x) γ.continuous (he x) 1 ht) 0
      change r (T.lift (0,x)) = γ 0 at h0
      rw [T.start,γ.source] at h0
      exact ⟨⟨x.val,h0⟩,hx⟩
  have : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp ha
  rw [← heq]
  exact isPathConnected_range hg

end ComplexGeometry
