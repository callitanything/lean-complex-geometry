module

import ComplexGeometry.Topology.Duality.FourManifold.IntegralCap
public import TauCeti.CategoryTheory.Linear.Int
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import ComplexGeometry.Topology.Duality.FourManifold.IntegralDuality
public import ComplexGeometry.Topology.Duality.FourManifold.IntegralProduct

/-!
# Detecting an integral Poincaré dual in degree two

Testing with the second integral homology group itself detects torsion
as well as the free part. The universal coefficient theorem provides
a cohomology class whose Kronecker map is the identity.
-/

public section

open CategoryTheory TauCeti AlgebraicTopology Module HomologicalComplex
open scoped MonoidalCategory TensorProduct

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace ComplexGeometry.Singular

variable {X E : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
  (o : HomologicalOrientation X E 4) (hd : finrank ℝ E = 4)

theorem kronecker_integralPoincareDuality {M : ModuleCat.{0} ℤ}
    (a : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2)
    (b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ M 2) :
    ((TopCat.of X).singularKronecker ℤ 2 b).hom (integralPoincareDuality o hd 2 2 rfl a) =
      o.evalFundamentalClass hd M (ContinuousMap.id X)
        ((TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
          (mulRight M) 2 2 4 rfl b a) := by
  rw [HomologicalOrientation.evalFundamentalClass_apply, HomologicalOrientation.mapFundamentalClass_id]
  change ((TopCat.of X).singularKronecker ℤ 2 b).hom
    (((TopCat.of X).singularCapAddHom ℤ (ρ_ _).inv (ρ_ integerCoefficients.{0}).hom
    (show 2 + 2 = 4 from rfl) (o.fundamentalClass hd)) a) = _
  erw [TopCat.singularCapAddHom_apply]
  exact ConcreteCategory.congr_hom (integralCap_kronecker_two a b) (o.fundamentalClass hd)

theorem singularKronecker_surjective_int (Y : TopCat.{0}) (M : ModuleCat.{0} ℤ) (n : ℕ) :
    Function.Surjective (Y.singularKronecker (R := integerCoefficients.{0}) (M := M) ℤ n) := by
  suffices ∀ L : Linear ℤ (ModuleCat.{0} ℤ),
      Function.Surjective (@TopCat.singularKronecker _ _ _ _ integerCoefficients.{0} M
        Y ℤ _ L n) from this Linear.preadditiveIntLinear
  intro L
  rw [Subsingleton.elim L ModuleCat.instLinear]
  exact Y.singularKronecker_surjective integerCoefficients.{0} M n

theorem integralPoincareDuality_eq_of_eval
    (a : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2)
    (c : IntegralHomology X 2)
    (h : ∀ (M : ModuleCat.{0} ℤ)
        (b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ M 2),
      o.evalFundamentalClass hd M (ContinuousMap.id X)
        ((TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
          (mulRight M) 2 2 4 rfl b a) =
        ((TopCat.of X).singularKronecker ℤ 2 b).hom c) :
    integralPoincareDuality o hd 2 2 rfl a = c := by
  let V := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj integerCoefficients.{0}).obj
    (TopCat.of X)
  obtain ⟨b,hb⟩ := singularKronecker_surjective_int (TopCat.of X) V 2 (𝟙 V)
  have he := (kronecker_integralPoincareDuality o hd a b).trans (h V b)
  rw [hb] at he
  exact he

theorem intersectionForm_eq_kronecker
    (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2) :
    intersectionForm o hd a b =
      (((TopCat.of X).singularKronecker ℤ 2 a).hom (integralPoincareDuality o hd 2 2 rfl b)).down := by
  rw [intersectionForm_apply, kronecker_integralPoincareDuality, mulRight_int]

end ComplexGeometry.Singular
