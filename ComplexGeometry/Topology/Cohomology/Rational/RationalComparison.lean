module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Comparison with the cohomology of rational chains

The comparison uses evaluation and extension of functionals. Neither
the cohomology equivalence nor its naturality requires finite generation.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology TensorProduct
open scoped ENat

namespace ComplexGeometry

open ANNS.AlgebraicTopology

/-- The categorical cohomology of rational singular chains with rational values. -/
abbrev RationalCohomology (X : Type) [TopologicalSpace X] (n : ℕ) :=
  (TopCat.of X).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n

/-- Rational chains versus integral chains with rational-valued functionals. -/
def rationalCohomologyEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    RationalCohomology X n ≃ₗ[ℤ] SingularCohomology X ℚ n := by
  exact ((((TopCat.of X).singularCohomologyDualEquiv (k := ℚ) n).trans
      (rationalHomologyEquiv X n).dualMap).trans
      (LinearMap.liftBaseChangeEquiv ℚ).symm).restrictScalars ℤ |>.trans
    (singularCohomologyDivisibleEquiv X ℚ n).symm

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

theorem eval_rationalCohomologyEquiv (α : RationalCohomology X n) (z : IntegralHomology X n) :
    evalSingular X ℚ n (rationalCohomologyEquiv X n α) z =
      ((TopCat.of X).singularKronecker ℚ n α).hom (IntegralHomology.toRational X n z) := by
  change (singularCohomologyDivisibleEquiv X ℚ n (rationalCohomologyEquiv X n α)) z = _
  simp only [rationalCohomologyEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.restrictScalars_apply,
    LinearMap.liftBaseChangeEquiv_symm_apply, LinearEquiv.dualMap_apply,
    TopCat.singularCohomologyDualEquiv_apply]
  rfl

theorem rationalCohomologyEquiv_pullback (f : C(X, Y)) (α : RationalCohomology Y n) :
    rationalCohomologyEquiv X n (TopCat.singularCohomologyMap (TopCat.ofHom f) n α) =
      singularPullback ℚ f n (rationalCohomologyEquiv Y n α) := by
  apply (singularCohomologyDivisibleEquiv X ℚ n).injective
  apply LinearMap.ext
  intro z
  change evalSingular X ℚ n (rationalCohomologyEquiv X n
      (TopCat.singularCohomologyMap (TopCat.ofHom f) n α)) z =
    evalSingular X ℚ n (singularPullback ℚ f n (rationalCohomologyEquiv Y n α)) z
  rw [eval_rationalCohomologyEquiv, Singular.evalSingular_pullback,
    eval_rationalCohomologyEquiv, IntegralHomology.toRational_map]
  have h := TopCat.singularKronecker_naturality (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ)
    (TopCat.ofHom f) ℚ n α
  exact ConcreteCategory.congr_hom h (IntegralHomology.toRational X n z)

theorem rationalCohomologyEquiv_symm_pullback (f : C(X, Y)) (α : SingularCohomology Y ℚ n) :
    (rationalCohomologyEquiv X n).symm (singularPullback ℚ f n α) =
      TopCat.singularCohomologyMap (TopCat.ofHom f) n ((rationalCohomologyEquiv Y n).symm α) := by
  apply (rationalCohomologyEquiv X n).injective
  rw [LinearEquiv.apply_symm_apply, rationalCohomologyEquiv_pullback,
    LinearEquiv.apply_symm_apply]

theorem bettiNumber_eq_finrank_rationalCohomology (X : Type) [TopologicalSpace X] (n : ℕ)
    [FiniteDimensional ℚ (RationalHomology X n)] :
    bettiNumber X n = (Module.finrank ℚ (RationalCohomology X n) : ℕ∞) := by
  rw [bettiNumber_eq_finrank_rational, TopCat.finrank_singularCohomology]

end ComplexGeometry
