module

public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart
public import Mathlib.Topology.Connected.PathConnected
import ComplexGeometry.Topology.Covering.Lift.LiftPathHomotopy
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Path connectedness from one path connected fiber and local products
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} (h : HasLocalProducts p)

include h

theorem HasLocalProducts.pathConnectedSpace [PathConnectedSpace B] (a : B)
    [PathConnectedSpace ↥(p ⁻¹' {a})] :
    PathConnectedSpace X := by
  classical
  obtain ⟨z⟩ := (inferInstance : Nonempty ↥(p ⁻¹' {a}))
  have H (x : X) : Joined x z.val := by
    let γ : Path (p x) a := PathConnectedSpace.somePath (p x) a
    let T := (h.nonempty_fiberPathLift γ).some
    let x' : ↥(p ⁻¹' {p x}) := ⟨x, rfl⟩
    let α : Path x (T.last x').val := {
      toFun := fun t ↦ T.lift (t, x')
      continuous_toFun := T.lift.continuous.comp (continuous_id.prodMk continuous_const)
      source' := T.start x'
      target' := rfl }
    let β : Path (T.last x') z := PathConnectedSpace.somePath _ _
    exact ⟨α.trans (β.map continuous_subtypeVal)⟩
  exact ⟨⟨z.val⟩, fun x y ↦ (H x).trans (H y).symm⟩

end ComplexGeometry
