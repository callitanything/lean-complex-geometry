module

import ComplexGeometry.Topology.Duality.FourManifold.DualEvaluation
public import ComplexGeometry.Topology.Duality.FourManifold.IntegralDuality
public import ComplexGeometry.Topology.Duality.FourManifold.IntegralProduct

/-!
# Integral intersection on the second homology of a closed oriented four-manifold
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Module Function

namespace ComplexGeometry.Singular

variable {X E : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
  (o : HomologicalOrientation X E 4) (hd : finrank ℝ E = 4)

def homologyIntersectionForm : LinearMap.BilinForm ℤ (IntegralHomology X 2) :=
  let e := (integralPoincareDuality o hd 2 2 rfl).symm.toLinearMap
  (intersectionForm o hd).comp e e

theorem homologyIntersectionForm_apply (x y : IntegralHomology X 2) :
    homologyIntersectionForm o hd x y =
      intersectionForm o hd ((integralPoincareDuality o hd 2 2 rfl).symm x)
        ((integralPoincareDuality o hd 2 2 rfl).symm y) :=
  rfl

theorem homologyIntersectionForm_symmetric : (homologyIntersectionForm o hd).IsSymm :=
  ⟨fun _ _ ↦ intersectionForm_comm o hd _ _⟩

theorem homologyIntersectionForm_dual
    (a : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2)
    (x : IntegralHomology X 2) :
    homologyIntersectionForm o hd (integralPoincareDuality o hd 2 2 rfl a) x =
      (((TopCat.of X).singularKronecker ℤ 2 a).hom x).down := by
  rw [homologyIntersectionForm_apply, LinearEquiv.symm_apply_apply, intersectionForm_eq_kronecker,
    LinearEquiv.apply_symm_apply]

/-- Every integral functional is intersection with an integral class. -/
theorem surjective_homologyIntersectionForm : Surjective (homologyIntersectionForm o hd) := by
  intro g
  let V := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj integerCoefficients.{0}).obj
    (TopCat.of X)
  let φ : V ⟶ integerCoefficients.{0} :=
    ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp g)
  obtain ⟨a,ha⟩ := singularKronecker_surjective_int (TopCat.of X) integerCoefficients.{0} 2 φ
  refine ⟨integralPoincareDuality o hd 2 2 rfl a, ?_⟩
  ext x
  rw [homologyIntersectionForm_dual, ha]
  rfl

end ComplexGeometry.Singular
