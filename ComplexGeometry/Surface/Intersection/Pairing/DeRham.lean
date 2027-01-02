module

public import ComplexGeometry.Surface.Orientation.FundamentalClass
import ComplexGeometry.Surface.Intersection.Pairing.RealSquare
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Topology.Cohomology.Real.RestrictionCup
public import ComplexGeometry.Topology.Cohomology.DeRhamCup.ClassProduct
public import ComplexGeometry.LineBundle.Chern.Periods
public import ComplexGeometry.Surface.Intersection.Pairing.RealIntersection

/-!
# The intersection form on de Rham classes

The topological intersection form of a compact complex surface, evaluated on the classes of two
closed two-forms, is the period of their exterior product on the fundamental class.
-/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry
open CategoryTheory TauCeti Module Singular
open scoped Manifold ContDiff MonoidalCategory TauCeti.ComplexManifold

attribute [local instance] MonoidalPreadditive.monoidalLinearInt
attribute [local instance 3000] Linear.preadditiveIntLinear

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]

variable (E) in
/-- The class with real values on integral chains of a real de Rham class. -/
@[expose] def deRhamRestriction (k : ℕ) (a : deRhamCohomology 𝓘(ℝ, E) X k) :
    (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) k :=
  restriction (deRhamHom 𝓘(ℝ, E) X k a)

/-- The values of the restriction are the periods. -/
theorem kronecker_deRhamRestriction {k : ℕ} (a : deRhamCohomology 𝓘(ℝ, E) X k)
    (c : IntegralHomology X k) :
    ((TopCat.of X).singularKronecker ℤ k (deRhamRestriction E k a)).hom c =
      deRhamPeriodEquiv E X k a c :=
  kronecker_restriction _ c

variable (hE : finrank ℂ E = 2)

/-- Evaluation of a real de Rham class of degree four on `surfaceFundamentalClass X hE`. It is the
period of the class on this homology class, by `fundamentalPeriod_apply`. -/
@[expose] def fundamentalPeriod : deRhamCohomology 𝓘(ℝ, E) X 4 →ₗ[ℝ] ℝ where
  toFun a := deRhamPeriodEquiv E X 4 a (surfaceFundamentalClass X hE)
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by rw [map_smul]; rfl

/-- The value of `fundamentalPeriod` is the period on the fundamental class. -/
theorem fundamentalPeriod_apply (a : deRhamCohomology 𝓘(ℝ, E) X 4) :
    fundamentalPeriod hE a = deRhamPeriodEquiv E X 4 a (surfaceFundamentalClass X hE) := rfl

variable (X) in
/-- The intersection form on de Rham classes of degree two. By
`deRhamIntersectionForm_eq_surfaceRealIntersectionForm` it is the topological intersection form. -/
@[expose] def deRhamIntersectionForm : LinearMap.BilinForm ℝ (deRhamCohomology 𝓘(ℝ, E) X 2) :=
  (deRhamProduct 𝓘(ℝ, E) X 2 2).compr₂ (fundamentalPeriod hE)

/-- **The intersection form on de Rham classes** is the topological intersection form. -/
theorem deRhamIntersectionForm_eq_surfaceRealIntersectionForm
    (a b : deRhamCohomology 𝓘(ℝ, E) X 2) :
    deRhamIntersectionForm X hE a b =
      surfaceRealIntersectionForm X hE (deRhamRestriction E 2 a) (deRhamRestriction E 2 b) :=
  ((surfaceRealIntersectionForm_apply hE _ _).trans (by
    rw [HomologicalOrientation.evalFundamentalClass_apply,
      HomologicalOrientation.mapFundamentalClass_id, deRhamRestriction, deRhamRestriction,
      ← restriction_cup, ← deRhamHom_product]
    exact kronecker_restriction _ _)).symm

/-- The intersection form on de Rham classes is symmetric. -/
theorem deRhamIntersectionForm_comm (a b : deRhamCohomology 𝓘(ℝ, E) X 2) :
    deRhamIntersectionForm X hE a b = deRhamIntersectionForm X hE b a := by
  rw [deRhamIntersectionForm_eq_surfaceRealIntersectionForm,
    deRhamIntersectionForm_eq_surfaceRealIntersectionForm, surfaceRealIntersectionForm_comm]

/-- A de Rham class with the periods of the first Chern class of a line bundle restricts to the
real values of the integral class. -/
theorem deRhamRestriction_eq_of_chernPeriods {ι : Type*} (L : LineCocycle E X ι)
    (a : deRhamCohomology 𝓘(ℝ, E) X 2)
    (h : ∀ c, deRhamPeriodEquiv E X 2 a c = (L.chernPeriods c : ℝ)) :
    deRhamRestriction E 2 a =
      toRealValues X 2 1 (integralEvaluationEquiv X 2 L.firstChernLift) := by
  refine eq_of_kronecker fun c ↦ ?_
  rw [kronecker_deRhamRestriction, h, kronecker_toRealValues]
  refine Eq.trans ?_ (congrArg (realCoefficient 1).hom (LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom
    (singularKronecker_integralEvaluationEquiv X 2 L.firstChernLift)) c)).symm
  refine Eq.trans ?_ (realCoefficient_apply _ _).symm
  rw [mul_one]
  exact congrArg (Int.cast (R := ℝ)) (L.kronecker_firstChernLift c).symm

/-- On a connected surface, the intersection number of two line bundles is the period of the product
of two de Rham classes with the periods of their first Chern classes. -/
theorem period_product_eq_intersectionNumber [ConnectedSpace X] {ι : Type*} {κ : Type*}
    (L : LineCocycle E X ι) (K : LineCocycle E X κ) (a b : deRhamCohomology 𝓘(ℝ, E) X 2)
    (ha : ∀ c, deRhamPeriodEquiv E X 2 a c = (L.chernPeriods c : ℝ))
    (hb : ∀ c, deRhamPeriodEquiv E X 2 b c = (K.chernPeriods c : ℝ)) :
    deRhamPeriodEquiv E X 4 (deRhamProduct 𝓘(ℝ, E) X 2 2 a b) (surfaceFundamentalClass X hE) =
      L.intersectionNumber hE K := by
  change deRhamIntersectionForm X hE a b = _
  rw [deRhamIntersectionForm_eq_surfaceRealIntersectionForm,
    deRhamRestriction_eq_of_chernPeriods L a ha,
    deRhamRestriction_eq_of_chernPeriods K b hb, L.intersectionNumber_eq_chern hE K]
  exact (realIntersectionForm_toRealValues _ _ _ _ 1 1).trans (by rw [one_mul, one_mul]; rfl)

end ComplexGeometry
