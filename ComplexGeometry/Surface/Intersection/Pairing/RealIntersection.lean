module

public import ComplexGeometry.Topology.Duality.FourManifold.RealProduct
public import ComplexGeometry.Surface.Intersection.Pairing.IntersectionCup
public import ComplexGeometry.Manifold.Topology.CompactHomology

/-!
# Real cup evaluation and the integral intersection matrix of a complex surface
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory TauCeti Singular Module HomologicalComplex
open scoped MonoidalCategory TensorProduct

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]

variable (X) in
/-- Real-valued cochains on integral chains, evaluated in precisely the
orientation used for the integral surface intersection form. -/
@[expose] def surfaceRealIntersectionForm (d : finrank ℂ E = 2) :
    (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) 2 →ₗ[ℤ]
      (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) 2 →ₗ[ℤ] ℝ :=
  realIntersectionForm (complexFundamentalOrientation X (r := 1) d)
    (real_dimension_of_complex (r := 1) d)

/-- The real intersection form evaluates the cup product on the surface fundamental class. -/
theorem surfaceRealIntersectionForm_apply (d : finrank ℂ E = 2)
    (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) 2) :
    surfaceRealIntersectionForm X d a b =
      (complexFundamentalOrientation X (r := 1) d).evalFundamentalClass
        (real_dimension_of_complex (r := 1) d) (ModuleCat.of ℤ ℝ) (ContinuousMap.id X)
        ((TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
          realMultiplication 2 2 4 rfl a b) := rfl

variable (X) in
theorem exists_surfaceRealIntersectionForm_expansion (d : finrank ℂ E = 2) :
    ∃ v : Fin (finrank ℤ (IntegralHomology X 2)) →
      (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2,
    ∀ a : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) 2,
      ∃ x : Fin (finrank ℤ (IntegralHomology X 2)) → ℝ,
        a = ∑ i, toRealValues X 2 (x i) (v i) ∧
        surfaceRealIntersectionForm X d a a =
          ∑ i, ∑ j, x i * x j * (surfaceIntersectionForm X d (v i) (v j) : ℝ) := by
  let := moduleFinite_integralHomology_compact E X 2
  exact exists_realIntersectionForm_expansion (complexFundamentalOrientation X (r := 1) d)
    (real_dimension_of_complex (r := 1) d)

end ComplexGeometry
