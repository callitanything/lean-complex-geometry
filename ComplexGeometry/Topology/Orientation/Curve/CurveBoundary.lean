module

public import ComplexGeometry.Topology.Orientation.Curve.CurveFundamentalClass
import ComplexGeometry.Topology.Orientation.Curve.RadialBoundary
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import ComplexGeometry.Topology.Orientation.Curve.ChartBoundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The local circle of the complex fundamental class

We specify both the fundamental class and the angular parametrization.
The sign comes from the reduced zero-sphere generator used in the
construction of the homological orientation.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology TauCeti
open scoped Manifold ContDiff

namespace ComplexGeometry.Singular

variable {B : Type} [TopologicalSpace B] [T2Space B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ, ℂ) 1 B] [CompactSpace B] (b : B)

theorem localize_complexFundamentalClass :
    (TopPair.ofSubset (X := TopCat.of B) {b}ᶜ).singularHomologyπ integerCoefficients.{0} 2
        (complexFundamentalClass B) = (complexHomologicalOrientation B b).val := by
  rw [complexFundamentalClass_def]
  exact ((complexHomologicalOrientation B).singularHomologyπ_fundamentalClass
    Complex.finrank_real_complex (isCompact_singleton (x := b))).trans
    ((complexHomologicalOrientation B).fundamentalClassOn_singleton
      Complex.finrank_real_complex b _)

theorem chartBoundary_complexFundamentalClass :
    (chartBoundary (chartAt ℂ b) (mem_chart_source ℂ b)).hom
      ((TopPair.ofSubset (X := TopCat.of B) {b}ᶜ).singularHomologyπ integerCoefficients.{0} 2
        (complexFundamentalClass B)) = -positiveTurn := by
  rw [localize_complexFundamentalClass, complexHomologicalOrientation_apply]
  exact chartBoundary_localOrientation _ _

/-- The local boundary of the fundamental class of a curve is counterclockwise. -/
theorem chartBoundary_curveFundamentalClass :
    (chartBoundary (chartAt ℂ b) (mem_chart_source ℂ b)).hom
      ((TopPair.ofSubset (X := TopCat.of B) {b}ᶜ).singularHomologyπ integerCoefficients.{0} 2
        (curveFundamentalClass B)) = positiveTurn := by
  rw [curveFundamentalClass]
  erw [map_neg, map_neg, chartBoundary_complexFundamentalClass, neg_neg]

/-- Localize the fundamental class, take any representative by excision
and apply the angular coordinate to its ordinary relative boundary. -/
theorem map_boundary_complexFundamentalClass {D : Set B} (hs : D ⊆ (chartAt ℂ b).source)
    (f : C((Subtype.val ⁻¹' ({b}ᶜ : Set B) : Set D), Circle))
    (hf : ∀ z, (f z : ℂ) = ‖chartAt ℂ b z.val.val - chartAt ℂ b b‖⁻¹ •
      (chartAt ℂ b z.val.val - chartAt ℂ b b))
    (t : ((TopPair.interPair (X := TopCat.of B) D {b}ᶜ).singularHomology
      integerCoefficients.{0} 2 : ModuleCat.{0} ℤ))
    (h : (TopPair.ofSubset (X := TopCat.of B) {b}ᶜ).singularHomologyπ integerCoefficients.{0} 2
      (complexFundamentalClass B) = TopPair.singularHomologyMap
        (TopPair.excisionMap (X := TopCat.of B) D {b}ᶜ) integerCoefficients.{0} 2 t) :
    FirstHomology.map f ((TopPair.interPair (X := TopCat.of B) D {b}ᶜ).singularHomologyδ
      integerCoefficients.{0} 2 1 rfl t) = -positiveTurn := by
  have hf' : f = radialChart (chartAt ℂ b) (mem_chart_source ℂ b) hs :=
    ContinuousMap.ext fun z ↦ Circle.ext ((hf z).trans (radialChart_apply _ _ _ z).symm)
  rw [hf', ← chartBoundary_excisionMap_apply, ← h, chartBoundary_complexFundamentalClass]

end ComplexGeometry.Singular
