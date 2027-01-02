module

public import ComplexGeometry.Topology.Cohomology.Linear.AbelianGroups

/-!
# Naturality of the change of integral linear structures
-/

public section

open CategoryTheory ANNS.AlgebraicTopology

namespace ComplexGeometry.Singular

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ)

/-- The change of integral linear structure commutes with pullback. -/
theorem integralEvaluationEquiv_pullback (f : C(Y, X)) (α : IntegralCohomology X n) :
    integralEvaluationEquiv Y n
      (@TopCat.singularCohomologyMap _ _ _ _ integerCoefficients.{0} ℤ _ ModuleCat.instLinear
        integerCoefficients.{0} _ _ (TopCat.ofHom f) n α) =
      TopCat.singularCohomologyMap (TopCat.ofHom f) n (integralEvaluationEquiv X n α) :=
  TopCat.singularCohomologyMap_comp_eqToHom_apply
    integerCoefficients.{0} integerCoefficients.{0} ModuleCat.instLinear
    Linear.preadditiveIntLinear (Subsingleton.elim _ _) (TopCat.ofHom f) n α

/-- The composite of the inverse of `integralCohomologyEquiv` with `integralEvaluationEquiv`
commutes with pullback. Only the first of these two maps is inverted. -/
theorem integralEvaluationEquiv_symm_pullback (f : C(Y, X)) (α : SingularCohomology X ℤ n) :
    integralEvaluationEquiv Y n
      ((integralCohomologyEquiv Y n).symm (singularPullback ℤ f n α)) =
      TopCat.singularCohomologyMap (TopCat.ofHom f) n
        (integralEvaluationEquiv X n ((integralCohomologyEquiv X n).symm α)) := by
  rw [integralCohomologyEquiv_symm_pullback, integralEvaluationEquiv_pullback]

end ComplexGeometry.Singular
