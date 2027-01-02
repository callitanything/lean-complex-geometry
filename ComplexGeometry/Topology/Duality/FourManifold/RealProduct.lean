module

import ComplexGeometry.Topology.Cohomology.Real.ScalarCup
import ComplexGeometry.Topology.Cohomology.Real.IntegralSpan
public import ComplexGeometry.Topology.Cohomology.Real.Coefficients
public import ComplexGeometry.Topology.Duality.FourManifold.IntegralProduct
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology

/-!
# The intersection pairing with real cochain values
-/

public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory TauCeti AlgebraicTopology Module HomologicalComplex
open scoped MonoidalCategory TensorProduct

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {X E : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
  (o : HomologicalOrientation X E 4) (hd : finrank ℝ E = 4)

/-- Evaluation of the real-valued cup product on the integral fundamental
class. The linear maps record additivity over the chain coefficient ring. -/
@[expose] def realIntersectionForm :
    (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) 2 →ₗ[ℤ]
      (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) 2 →ₗ[ℤ] ℝ :=
  let ev := o.evalFundamentalClass hd (ModuleCat.of ℤ ℝ) (ContinuousMap.id X)
  let cup := (TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv realMultiplication 2 2 4 rfl
  cup.compr₂ₛₗ ev

theorem realIntersectionForm_apply
    (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) 2) :
    realIntersectionForm o hd a b =
      o.evalFundamentalClass hd (ModuleCat.of ℤ ℝ) (ContinuousMap.id X)
        ((TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
          realMultiplication 2 2 4 rfl a b) := rfl

/-- The real intersection of weighted integral classes is their integral intersection multiplied by the two weights. -/
theorem realIntersectionForm_toRealValues
    (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2) (r s : ℝ) :
    realIntersectionForm o hd (toRealValues X 2 r a) (toRealValues X 2 s b) =
      r * s * (intersectionForm o hd a b : ℝ) := by
  rw [realIntersectionForm_apply,intersectionForm_apply, cup_toRealValues,
    HomologicalOrientation.evalFundamentalClass_apply,
    HomologicalOrientation.evalFundamentalClass_apply,kronecker_toRealValues,
    ModuleCat.hom_comp,LinearMap.comp_apply]
  exact (realCoefficient_apply _ _).trans (mul_comm _ _)

theorem realIntersectionForm_sum {I J : Type*} [Fintype I] [Fintype J]
    (v : I → (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2)
    (w : J → (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2)
    (x : I → ℝ) (y : J → ℝ) :
    realIntersectionForm o hd (∑ i, toRealValues X 2 (x i) (v i))
      (∑ j, toRealValues X 2 (y j) (w j)) =
    ∑ i, ∑ j, x i * y j * (intersectionForm o hd (v i) (w j) : ℝ) := by
  simp only [map_sum,LinearMap.sum_apply,realIntersectionForm_toRealValues]
  exact Finset.sum_comm

/-- The finite integral family depends only on the space. It is chosen
before the real class. The cup products use the given orientation. -/
theorem exists_realIntersectionForm_expansion
    [Module.Finite ℤ (IntegralHomology X 2)] :
    ∃ v : Fin (finrank ℤ (IntegralHomology X 2)) →
      (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2,
    ∀ a : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) 2,
      ∃ x : Fin (finrank ℤ (IntegralHomology X 2)) → ℝ,
        a = ∑ i, toRealValues X 2 (x i) (v i) ∧
        realIntersectionForm o hd a a =
          ∑ i, ∑ j, x i * x j * (intersectionForm o hd (v i) (v j) : ℝ) := by
  obtain ⟨v,hv⟩ := exists_integral_span_real_values X 2
  refine ⟨v,fun a ↦ ?_⟩
  obtain ⟨x,he⟩ := hv a
  exact ⟨x,he,by rw [he,realIntersectionForm_sum]⟩

end ComplexGeometry.Singular
