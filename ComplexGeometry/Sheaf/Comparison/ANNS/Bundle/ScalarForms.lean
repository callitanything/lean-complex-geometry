module

import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.FunctionForms
public import ANNS.ChapterIII.HolomorphicOmega
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.TensorUnit

/-!
# Scalar forms of type (p,0) and functions

A holomorphic form corresponds to its tensor product with the constant
section of the trivial line. In degree zero this is the unit isomorphism used
for functions, so the comparison with functions applies.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold TensorProduct
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry TopologicalSpace CategoryTheory Opposite
open HolBundle HolBundle.Presentation ANNS.ChapterII ANNS.ChapterII.Ringed.Descent.Frame
open ANNS.ChapterII.Ringed ANNS.ChapterII.Ringed.Modules ANNS.ChapterII.Ringed.RankDescent

namespace ComplexGeometry.ANNSComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n : ℕ} (h : A.Pure n)
variable {U : Opens X}

variable (A) in
/-- The constant section one of the trivial line. -/
def lineUnit (U : Opens X) : sec (Line.trivial A).sheaf U :=
  (ProductBundle.lineIso A).inv.val.app (op U) (oneSection (X := InternalHom.space A.functions) U)

theorem lineIso_lineUnit (U : Opens X) :
    (ProductBundle.lineIso A).hom.val.app (op U) (lineUnit A U) =
      oneSection (X := InternalHom.space A.functions) U :=
  congrArg (fun f : InternalHom.scalars (InternalHom.space A.functions) ⟶
      InternalHom.scalars (InternalHom.space A.functions) ↦
    (f.val.app (op U)).hom (oneSection (X := InternalHom.space A.functions) U))
      (ProductBundle.lineIso A).inv_hom_id

theorem lineUnit_value (y : U) (i : Fin 1) :
    (show Fin 1 → ℂ from (Line.trivial A).data.predicate.ev (lineUnit A U) y) i = 1 := by
  have hv := congrArg (fun s : A.functions.ring U ↦ s.val y) (lineIso_lineUnit (A := A) U)
  rw [Subsingleton.elim i 0]
  exact (ProductBundle.coefficient_apply (lineUnit A U) y).symm.trans hv

/-- Under the unit isomorphism a form `w` corresponds to `w ⊗ 1`. -/
theorem omegaTrivial_inv_app (p : ℕ) (w : sec (Tangent.omega h p) U) :
    (Tangent.omegaTrivial h p).inv.val.app (op U) w =
      (Tangent.omegaTensor h p (Line.trivial A)).hom.val.app (op U)
        (pureTensor w (lineUnit A U)) := by
  let Z := Tangent.omegaTrivial h p
  let T := Tangent.omegaTensor h p (Line.trivial A)
  let u := pureTensor w (lineUnit A U)
  have h₁ : T.inv.val.app (op U) (T.hom.val.app (op U) u) = u :=
    congrArg (fun f : (Modules.tensor (Line.trivial A).sheaf).obj (Tangent.omega h p) ⟶
      (Modules.tensor (Line.trivial A).sheaf).obj (Tangent.omega h p) ↦
        (f.val.app (op U)).hom u) T.hom_inv_id
  have h₂ := pureTensor_second (ProductBundle.lineIso A).hom w (lineUnit A U)
  rw [lineIso_lineUnit] at h₂
  have hz : Z.hom.val.app (op U) (T.hom.val.app (op U) u) = w := by
    change ((tensorUnit (InternalHom.space A.functions)).app (Tangent.omega h p)).hom.val.app (op U)
      (((RankDescent.tensorSecond (Tangent.omega h p)).map (ProductBundle.lineIso A).hom).val.app (op U)
        (T.inv.val.app (op U) (T.hom.val.app (op U) u))) = w
    rw [h₁]
    erw [h₂]
    exact tensorUnit_pure (Tangent.omega h p) w
  have hi : Z.inv.val.app (op U) (Z.hom.val.app (op U) (T.hom.val.app (op U) u)) =
      T.hom.val.app (op U) u :=
    congrArg (fun f : Tangent.omegaWith h p (Line.trivial A) ⟶
      Tangent.omegaWith h p (Line.trivial A) ↦ (f.val.app (op U)).hom (T.hom.val.app (op U) u))
        Z.hom_inv_id
  rw [hz] at hi
  exact hi

theorem omegaTrivial_inv_value (p : ℕ) (w : sec (Tangent.omega h p) U) (y : U) :
    (Tangent.valued h p (Line.trivial A)).data.predicate.ev
      ((Tangent.omegaTrivial h p).inv.val.app (op U) w) y =
        (Tangent.forms h p).data.predicate.ev w y ⊗ₜ[ℂ]
          (Line.trivial A).data.predicate.ev (lineUnit A U) y := by
  rw [omegaTrivial_inv_app]
  exact Tensor.iso_pure (Tangent.forms h p).data (Line.trivial A).data w (lineUnit A U) y

/-- Forms of degree zero as sections of the trivial line. -/
def zeroLineIso : Tangent.omega h 0 ≅ (Line.trivial A).sheaf :=
  (Tangent.forms h 0).data.sheafIso _ (Exterior.zeroIso (Tangent.cotangent h).data)

theorem zeroLineIso_value (w : sec (Tangent.omega h 0) U) (y : U) :
    (Line.trivial A).data.predicate.ev ((zeroLineIso h).hom.val.app (op U) w) y =
      exteriorPower.zeroEquiv ℂ _ ((Tangent.forms h 0).data.predicate.ev w y) •
        (Line.trivial A).data.predicate.ev (lineUnit A U) y := by
  have hm := (Tangent.forms h 0).data.map_apply _
    (Exterior.zeroIso (Tangent.cotangent h).data).property w y
  refine hm.trans (funext fun i : Fin 1 ↦ ?_)
  let z := exteriorPower.zeroEquiv ℂ _ ((Tangent.forms h 0).data.predicate.ev w y)
  change z = z * (show Fin 1 → ℂ from (Line.trivial A).data.predicate.ev (lineUnit A U) y) i
  rw [lineUnit_value,mul_one]

/-- In degree zero the two unit isomorphisms agree: `w ⊗ 1 = 1 ⊗ w`. -/
theorem omegaTrivial_inv_zero :
    (Tangent.omegaTrivial h 0).inv =
      (zeroLineIso h).hom ≫ (Tangent.omegaWithZero h (Line.trivial A)).inv := by
  ext U w
  let V : Opens X := unop U
  let w' : sec (Tangent.omega h 0) V := w
  apply (Tangent.valued h 0 (Line.trivial A)).data.predicate.ext
  intro y
  refine (omegaTrivial_inv_value h 0 w' y).trans (Eq.trans ?_
    (omegaWithZero_inv_value h (Line.trivial A) ((zeroLineIso h).hom.val.app (op V) w') y).symm)
  have hw : (Tangent.forms h 0).data.predicate.ev w' y =
      exteriorPower.zeroEquiv ℂ _ ((Tangent.forms h 0).data.predicate.ev w' y) •
        (Tangent.forms h 0).data.predicate.ev (omegaUnit h V) y := by
    apply (exteriorPower.zeroEquiv ℂ _).injective
    rw [map_smul,omegaUnit_value,smul_eq_mul,mul_one]
  rw [zeroLineIso_value]
  exact (congrArg (· ⊗ₜ[ℂ] (Line.trivial A).data.predicate.ev (lineUnit A V) y) hw).trans
    (TensorProduct.smul_tmul _ _ _)

end ComplexGeometry.ANNSComparison
