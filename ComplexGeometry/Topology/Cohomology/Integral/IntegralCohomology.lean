module

import ComplexGeometry.Topology.Cohomology.Evaluation.CochainNaturality
public import ComplexGeometry.Topology.Cohomology.Rational.RationalCohomology
public import ComplexGeometry.Topology.Cohomology.Evaluation.CochainEvaluation

/-!
# Integral comparison in the coefficients of the Thom class

The chain groups already have the same coefficients. Only the
cochain values need to be changed from lifted to ordinary integers.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace ComplexGeometry.Singular

-- Use the same integral scalar action as the universal coefficient isomorphism.
attribute [local instance 2000] ModuleCat.instLinear

open ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains

/-- Integral cohomology with the coefficients of the Euler and Thom classes. -/
abbrev IntegralCohomology (X : Type) [TopologicalSpace X] (n : ℕ) :=
  (TopCat.of X).singularCohomology integerCoefficients ℤ integerCoefficients n

/-- Compare integral singular cohomology with lifted values to the ordinary quotient. -/
def integralCohomologyEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    IntegralCohomology X n ≃ₗ[ℤ] SingularCohomology X ℤ n :=
  ((TopCat.of X).singularCohomologyValueIso (R := integerCoefficients) ℤ
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso n).toLinearEquiv.trans
    (singularCohomologyEquiv X ℤ n)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ)

/-- The comparison with cochain cohomology commutes with pullback. -/
theorem integralCohomologyEquiv_pullback (f : C(Y, X)) (α : IntegralCohomology X n) :
    integralCohomologyEquiv Y n (TopCat.singularCohomologyMap (TopCat.ofHom f) n α) =
      singularPullback ℤ f n (integralCohomologyEquiv X n α) := by
  simp only [integralCohomologyEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    TopCat.singularCohomologyValueIso_hom]
  change singularCohomologyEquiv Y ℤ n
      ((TopCat.of Y).singularCohomologyValueMap (R := integerCoefficients) ℤ
        (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom n
        (TopCat.singularCohomologyMap (TopCat.ofHom f) n α)) = _
  rw [TopCat.singularCohomologyValueMap_singularCohomologyMap_apply,
    singularCohomologyEquiv_pullback]

/-- The inverse cochain comparison commutes with pullback. -/
theorem integralCohomologyEquiv_symm_pullback (f : C(Y, X)) (α : SingularCohomology X ℤ n) :
    (integralCohomologyEquiv Y n).symm (singularPullback ℤ f n α) =
      TopCat.singularCohomologyMap (TopCat.ofHom f) n ((integralCohomologyEquiv X n).symm α) := by
  apply (integralCohomologyEquiv Y n).injective
  rw [LinearEquiv.apply_symm_apply, integralCohomologyEquiv_pullback,
    LinearEquiv.apply_symm_apply]

/-- The cochain comparison preserves evaluation on integral homology. -/
theorem eval_integralCohomologyEquiv (α : IntegralCohomology X n) (z : IntegralHomology X n) :
    evalSingular X ℤ n (integralCohomologyEquiv X n α) z =
      (((TopCat.of X).singularKronecker ℤ n α).hom z).down := by
  let e : ULift.{0} ℤ ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  let β := (TopCat.of X).singularCohomologyValueMap (R := integerCoefficients) ℤ e.toModuleIso.hom n α
  have h := evaluation_singularCohomologyEquiv ℤ n X β z
  have hk := TopCat.singularKronecker_coefficient_naturality (R := integerCoefficients)
    (TopCat.of X) ℤ e.toModuleIso.hom n α
  simp only [integralCohomologyEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    TopCat.singularCohomologyValueIso_hom]
  change ANNS.ChainCohomology.evaluation (integralSingularComplex X) ℤ n
    (singularCohomologyEquiv X ℤ n β) z = _
  rw [h]
  have hh := ConcreteCategory.congr_hom hk z
  exact hh

/-- Rationalization commutes with the comparison from integral singular cohomology. -/
theorem rationalize_integralCohomologyEquiv (α : IntegralCohomology X n) :
    rationalize X n (integralCohomologyEquiv X n α) =
      singularCohomologyEquiv X ℚ n
        ((TopCat.of X).singularCohomologyValueMap (R := integerCoefficients) ℤ
          (ModuleCat.ofHom ((fromInteger ℚ 1).comp
            (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toLinearMap)) n α) := by
  let e : ULift.{0} ℤ ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  let β := (TopCat.of X).singularCohomologyValueMap (R := integerCoefficients) ℤ e.toModuleIso.hom n α
  simp only [rationalize, integralCohomologyEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    TopCat.singularCohomologyValueIso_hom]
  change ordinaryCoefficientMap (simplices X) (fromInteger ℚ 1) n
    (singularCohomologyEquiv X ℤ n β) = _
  rw [← singularCohomologyEquiv_coeff (fromInteger ℚ 1) n β]
  apply congrArg (singularCohomologyEquiv X ℚ n)
  have h := TopCat.singularCohomologyValueMap_comp (R := integerCoefficients) (TopCat.of X) ℤ
    e.toModuleIso.hom (ModuleCat.ofHom (fromInteger ℚ 1)) n
  exact (ConcreteCategory.congr_hom h α).symm

end ComplexGeometry.Singular
