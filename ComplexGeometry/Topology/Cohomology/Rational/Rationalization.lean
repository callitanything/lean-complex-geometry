module

public import ComplexGeometry.Topology.Cohomology.Integral.IntegralCohomology
public import ComplexGeometry.Topology.Cohomology.Rational.RationalComparison

/-!
# Rationalization in categorical singular cohomology

Passing to rational chains and passing to rational-valued functionals
give the same evaluation on integral classes.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace ComplexGeometry.Singular

open ANNS.AlgebraicTopology

-- Use the same integral scalar action as the universal coefficient isomorphism.
attribute [local instance 2000] ModuleCat.instLinear

/-- Change both chains and values from lifted integers to rational numbers. -/
def IntegralCohomology.toRational (X : Type) [TopologicalSpace X] (n : ℕ) :
    IntegralCohomology X n →ₗ[ℤ] RationalCohomology X n :=
  (rationalCohomologyEquiv X n).symm.toLinearMap.comp
    ((rationalize X n).comp (integralCohomologyEquiv X n).toLinearMap)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

theorem rationalCohomologyEquiv_toRational (α : IntegralCohomology X n) :
    rationalCohomologyEquiv X n (IntegralCohomology.toRational X n α) =
      rationalize X n (integralCohomologyEquiv X n α) := by
  exact (rationalCohomologyEquiv X n).apply_symm_apply _

theorem IntegralCohomology.toRational_pullback (f : C(X, Y)) (α : IntegralCohomology Y n) :
    IntegralCohomology.toRational X n (TopCat.singularCohomologyMap (TopCat.ofHom f) n α) =
      TopCat.singularCohomologyMap (TopCat.ofHom f) n (IntegralCohomology.toRational Y n α) := by
  apply (rationalCohomologyEquiv X n).injective
  rw [rationalCohomologyEquiv_toRational, rationalCohomologyEquiv_pullback,
    rationalCohomologyEquiv_toRational, integralCohomologyEquiv_pullback,
    rationalize_pullback]

theorem singularKronecker_toRational (α : IntegralCohomology X n) (z : IntegralHomology X n) :
    ((TopCat.of X).singularKronecker ℚ n (IntegralCohomology.toRational X n α)).hom
        (IntegralHomology.toRational X n z) =
      ((((TopCat.of X).singularKronecker ℤ n α).hom z).down : ℚ) := by
  rw [← eval_rationalCohomologyEquiv, rationalCohomologyEquiv_toRational,
    eval_rationalize, eval_integralCohomologyEquiv]

/-- Integral cohomology need not be torsion free. The rationalized class vanishes
exactly when it evaluates to zero on every integral cycle. -/
theorem IntegralCohomology.toRational_eq_zero_iff (α : IntegralCohomology X n) :
    IntegralCohomology.toRational X n α = 0 ↔ (TopCat.of X).singularKronecker ℤ n α = 0 := by
  rw [← (rationalCohomologyEquiv X n).map_eq_zero_iff,
    rationalCohomologyEquiv_toRational, rationalize_eq_zero_iff]
  constructor
  · intro h
    apply ModuleCat.hom_ext
    ext z
    have hz := LinearMap.congr_fun h z
    simpa using (eval_integralCohomologyEquiv n α z).symm.trans hz
  · intro h
    ext z
    have hz := ConcreteCategory.congr_hom h z
    have hd := congrArg ULift.down hz
    exact (eval_integralCohomologyEquiv n α z).trans (by simpa using hd)

end ComplexGeometry.Singular
