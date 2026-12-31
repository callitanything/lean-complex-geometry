module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.TensorUnit
public import ANNS.ChapterIII.OmegaDolbeault

/-!
# Functions as forms of type (0,0)

A section of a bundle corresponds to its tensor product with the empty
exterior product. Its value at a point is the tensor product of the values.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.Ringed ANNS.ChapterII.Ringed.Modules
open ANNS.ChapterII.Ringed.RankDescent ANNS.ChapterII.Ringed.Descent.Frame
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open scoped TensorProduct

namespace ComplexGeometry.ANNSComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n r : ℕ} (h : A.Pure n)
variable {U : Opens X}

/-- The holomorphic form of degree zero with constant value one. -/
def omegaUnit (U : Opens X) : sec (Tangent.omega h 0) U :=
  (Tangent.omegaZero h).inv.val.app (op U) (oneSection (X := InternalHom.space A.functions) U)

theorem omegaZero_omegaUnit (U : Opens X) :
    (Tangent.omegaZero h).hom.val.app (op U) (omegaUnit h U) =
      oneSection (X := InternalHom.space A.functions) U :=
  congrArg (fun f : InternalHom.scalars (InternalHom.space A.functions) ⟶
      InternalHom.scalars (InternalHom.space A.functions) ↦
    (f.val.app (op U)).hom (oneSection (X := InternalHom.space A.functions) U))
      (Tangent.omegaZero h).inv_hom_id

theorem omegaUnit_value (y : U) :
    exteriorPower.zeroEquiv ℂ _ ((Tangent.forms h 0).data.predicate.ev (omegaUnit h U) y) = 1 := by
  let P := (Tangent.cotangent h).data
  let t := ((Tangent.forms h 0).data.sheafIso _ (Exterior.zeroIso P)).hom.val.app (op U) (omegaUnit h U)
  have ht : (ProductBundle.lineIso A).hom.val.app (op U) t = oneSection (X := InternalHom.space A.functions) U :=
    omegaZero_omegaUnit h U
  have hv := congrArg (fun s : A.functions.ring U ↦ s.val y) ht
  have hc := (ProductBundle.coefficient_apply t y).symm.trans hv
  have hm := (Tangent.forms h 0).data.map_apply _ (Exterior.zeroIso P).property (omegaUnit h U) y
  exact (congrFun hm 0).symm.trans hc

variable (E : Object A r)

/-- Under the unit isomorphism a section `s` corresponds to `1 ⊗ s`. -/
theorem omegaWithZero_inv_app (s : sec E.sheaf U) :
    (Tangent.omegaWithZero h E).inv.val.app (op U) s =
      (Tangent.omegaTensor h 0 E).hom.val.app (op U) (pureTensor (omegaUnit h U) s) := by
  let Z := Tangent.omegaWithZero h E
  let T := Tangent.omegaTensor h 0 E
  let w := pureTensor (omegaUnit h U) s
  have h₁ : T.inv.val.app (op U) (T.hom.val.app (op U) w) = w :=
    congrArg (fun f : (Modules.tensor E.sheaf).obj (Tangent.omega h 0) ⟶
      (Modules.tensor E.sheaf).obj (Tangent.omega h 0) ↦ (f.val.app (op U)).hom w) T.hom_inv_id
  have h₂ := pureTensor_first (Tangent.omegaZero h).hom (omegaUnit h U) s
  rw [omegaZero_omegaUnit] at h₂
  have h₃ := swap_pure (oneSection (X := InternalHom.space A.functions) U) s
  have h₄ := tensorUnit_pure E.sheaf s
  have hz : Z.hom.val.app (op U) (T.hom.val.app (op U) w) = s := by
    change ((tensorUnit (InternalHom.space A.functions)).app E.sheaf).hom.val.app (op U)
      ((swap _ E.sheaf).hom.val.app (op U)
        (((Modules.tensor E.sheaf).map (Tangent.omegaZero h).hom).val.app (op U)
          (T.inv.val.app (op U) (T.hom.val.app (op U) w)))) = s
    rw [h₁]
    erw [h₂,h₃]
    exact h₄
  have hi : Z.inv.val.app (op U) (Z.hom.val.app (op U) (T.hom.val.app (op U) w)) =
      T.hom.val.app (op U) w :=
    congrArg (fun f : Tangent.omegaWith h 0 E ⟶ Tangent.omegaWith h 0 E ↦
      (f.val.app (op U)).hom (T.hom.val.app (op U) w)) Z.hom_inv_id
  rw [hz] at hi
  exact hi

theorem omegaWithZero_inv_value (s : sec E.sheaf U) (y : U) :
    (Tangent.valued h 0 E).data.predicate.ev
      ((Tangent.omegaWithZero h E).inv.val.app (op U) s) y =
        (Tangent.forms h 0).data.predicate.ev (omegaUnit h U) y ⊗ₜ[ℂ] E.data.predicate.ev s y := by
  rw [omegaWithZero_inv_app]
  exact Tensor.iso_pure (Tangent.forms h 0).data E.data (omegaUnit h U) s y

end ComplexGeometry.ANNSComparison
