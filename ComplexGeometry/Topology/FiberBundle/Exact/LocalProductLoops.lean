module

public import ComplexGeometry.Topology.Plane.PlaneCover
import ComplexGeometry.Topology.Covering.Lift.LiftPathHomotopy
import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
public import Mathlib.Analysis.Convex.Contractible
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart
public import ComplexGeometry.Topology.Homology.Singular.SingularMap
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Surjectivity on loops for a locally trivial map
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {p : C(X, B)} {a : B}

theorem PlaneCover.pathConnectedSpace (D : PlaneCover a) : PathConnectedSpace B := by
  have hU : IsPathConnected D.U := by
    rw [isPathConnected_iff_pathConnectedSpace]
    let : ContractibleSpace D.U := D.left.contractibleSpace
    infer_instance
  have hV : IsPathConnected D.V := by
    rw [isPathConnected_iff_pathConnectedSpace]
    let : ContractibleSpace D.V := D.right.contractibleSpace
    infer_instance
  apply pathConnectedSpace_iff_univ.mpr
  rw [← D.cover]
  exact hU.union hV ⟨a, D.mem_U, D.mem_V⟩

namespace HasLocalProducts

variable (h : HasLocalProducts p)
include h

/-- Lift a based loop and close it inside its initial fiber. -/
theorem surjective_fundamentalGroup_mapOfEq [PathConnectedSpace ↥(p ⁻¹' {a})]
    (x : ↥(p ⁻¹' {a})) :
    Surjective (FundamentalGroup.mapOfEq p (show p x.val = a from x.property)) := by
  intro g
  obtain ⟨γ, hγ⟩ := Quotient.mk_surjective g.toPath
  let T := (h.nonempty_fiberPathLift γ).some
  let α : Path x.val (T.last x).val := {
    toFun := fun t ↦ T.lift (t,x)
    continuous_toFun := T.lift.continuous.comp (continuous_id.prodMk continuous_const)
    source' := T.start x
    target' := rfl }
  let β : Path (T.last x) x := PathConnectedSpace.somePath _ _
  let β' : Path (T.last x).val x.val := β.map continuous_subtypeVal
  let ω : Path x.val x.val := α.trans β'
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω), ?_⟩
  have hproj : ((ω.map p.continuous).cast x.property.symm x.property.symm) =
      γ.trans (Path.refl a) := by
    ext t
    change p ((α.trans β') t) = (γ.trans (Path.refl a)) t
    simp only [Path.trans_apply]
    split_ifs with ht
    · exact T.over _ _
    · exact (β _).property
  rw [FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk (ω.map p.continuous)).cast
    x.property.symm x.property.symm) = g
  rw [← Path.Homotopic.Quotient.mk_cast, hproj]
  have hh : Path.Homotopic.Quotient.mk (γ.trans (Path.refl a)) =
      Path.Homotopic.Quotient.mk γ := Quotient.sound ⟨Path.Homotopy.transRefl γ⟩
  rw [hh]
  exact congrArg FundamentalGroup.fromPath hγ

theorem surjective_firstHomology [PathConnectedSpace B] (a : B)
    [PathConnectedSpace ↥(p ⁻¹' {a})] :
    Surjective (FirstHomology.map p) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥(p ⁻¹' {a}))
  intro z
  obtain ⟨g, hg⟩ := (isAbelianization_hurewicz a).surjective (Multiplicative.ofAdd z)
  obtain ⟨k, hk⟩ := h.surjective_fundamentalGroup_mapOfEq x g
  refine ⟨(hurewicz x.val k).toAdd, ?_⟩
  rw [hurewicz_mapOfEq x.val p x.property, hk, hg]
  rfl

end HasLocalProducts

end ComplexGeometry
