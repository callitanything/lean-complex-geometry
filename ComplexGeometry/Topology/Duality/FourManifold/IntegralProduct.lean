module

public import ComplexGeometry.Topology.Homology.Singular.SimplicialChains
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import ComplexGeometry.Topology.Cohomology.Support.TopEvaluation

/-!
# Integral products and the pairing of a closed oriented four-manifold
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Module HomologicalComplex
open scoped MonoidalCategory TensorProduct

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace ComplexGeometry.Singular

/-- The action by the integers in the second variable of a product. -/
def mulRight (M : ModuleCat.{0} ℤ) : M ⊗ integerCoefficients.{0} ⟶ M :=
  (M ◁ (ULift.moduleEquiv (M := ℤ) (R := ℤ)).toModuleIso.hom) ≫ (ρ_ M).hom

private theorem mulRight_tmul (M : ModuleCat.{0} ℤ) (x : M) (a : ULift.{0} ℤ) :
    mulRight M (x ⊗ₜ a) = a.down • x := by
  rw [mulRight, ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
  exact int_smul_eq_zsmul M.isModule a.down x

theorem mulRight_one (M : ModuleCat.{0} ℤ) (x : M) :
    mulRight M (x ⊗ₜ (1 : ULift.{0} ℤ)) = x := by
  rw [mulRight_tmul]
  exact one_smul ℤ x

theorem mulRight_int : mulRight integerCoefficients.{0} = (ModuleCat.uliftTensorSelfIso ℤ).hom := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
  rw [mulRight_tmul, ModuleCat.uliftTensorSelfIso_hom_tmul]
  apply ULift.ext
  change b.down • a.down = a.down * b.down
  rw [zsmul_eq_mul, Int.cast_id, mul_comm]

theorem int_mul_swap :
    (β_ integerCoefficients.{0} integerCoefficients.{0}).hom ≫
      (ModuleCat.uliftTensorSelfIso ℤ).hom = (ModuleCat.uliftTensorSelfIso ℤ).hom := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
  rw [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
    ModuleCat.uliftTensorSelfIso_hom_tmul, ModuleCat.uliftTensorSelfIso_hom_tmul, mul_comm]

theorem int_comul_swap :
    (ModuleCat.uliftTensorSelfIso ℤ).inv ≫ (β_ integerCoefficients.{0} integerCoefficients.{0}).hom =
      (ModuleCat.uliftTensorSelfIso ℤ).inv := by
  rw [← cancel_mono (ModuleCat.uliftTensorSelfIso ℤ).hom, Category.assoc, int_mul_swap]

theorem cup_comm_two {X : TopCat.{0}}
    (a b : X.singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2) :
    X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl a b =
      X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl b a := by
  simpa using X.singularCup_gradedComm ℤ int_comul_swap int_mul_swap
    (show 2 + 2 = 4 from rfl) b a

variable {X E : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
  (o : HomologicalOrientation X E 4) (hd : finrank ℝ E = 4)

/-- The integral cup pairing of an oriented closed four-manifold. -/
def intersectionForm :
    LinearMap.BilinForm ℤ ((TopCat.of X).singularCohomology integerCoefficients.{0} ℤ
      integerCoefficients.{0} 2) :=
  let ev := ULift.moduleEquiv.toLinearMap.comp (o.evalFundamentalClass hd
    integerCoefficients.{0} (ContinuousMap.id X))
  let cup := (TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
    (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl
  cup.compr₂ₛₗ ev

theorem intersectionForm_apply
    (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2) :
    intersectionForm o hd a b =
      (o.evalFundamentalClass hd integerCoefficients.{0} (ContinuousMap.id X)
        ((TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
          (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl a b)).down :=
  rfl

theorem intersectionForm_comm
    (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2) :
    intersectionForm o hd a b = intersectionForm o hd b a := by
  rw [intersectionForm_apply, intersectionForm_apply, cup_comm_two]

end ComplexGeometry.Singular
