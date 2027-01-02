module

import ComplexGeometry.Topology.Orientation.Curve.CurveBoundary
public import ComplexGeometry.Topology.Orientation.Curve.CurveFundamentalClass
import ComplexGeometry.Topology.Excision.ExcisionLift
import ComplexGeometry.Curve.Chern.PointLogEvaluation
import ComplexGeometry.Topology.Winding.Exponential
import ComplexGeometry.Curve.Chern.DivisorChern
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.LineBundle.Chern.Periods
public import ComplexGeometry.Topology.Orientation.Curve.CircleCoordinate
public import ComplexGeometry.Topology.Winding.Circle

/-!
# Evaluation of the exponential Chern class on the complex fundamental class

The sign relates the angular convention for the exponential sequence
to the suspension convention for the homological orientation.
-/

public section

open CategoryTheory TauCeti
open scoped Manifold ContDiff

namespace ComplexGeometry

open Singular

theorem Singular.Winding.circlePeriods_positiveTurn :
    Winding.circlePeriods positiveTurn = 1 :=
  Winding.circlePeriods_expLoop Circle.expLoop Circle.expLoop_apply

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B]

namespace CurveDivisor

theorem chernPeriods_point_complexFundamentalClass (b : B) :
    (line (point b)).chernPeriods (complexFundamentalClass B) = -1 := by
  let D := (chartAt ℂ b).source
  have hD : IsOpen D := (chartAt ℂ b).open_source
  have hb : b ∈ D := mem_chart_source ℂ b
  obtain ⟨t, ht, -⟩ := existsUnique_excisionLift hD isClosed_singleton
    (Set.singleton_subset_iff.mpr hb) (complexFundamentalClass B : IntegralHomology B 2)
  have hs : D ⊆ (chartAt ℂ b).source := Set.Subset.rfl
  refine (chernPeriods_point_eq_circle b hD hb hs _ t ht).trans ?_
  have he := map_boundary_complexFundamentalClass b hs
    (Winding.radial (puncturedParameter b D hs) (puncturedParameter_ne_zero b D hs))
    (fun _ ↦ rfl) t ht
  erw [he, map_neg, Winding.circlePeriods_positiveTurn]

end CurveDivisor

variable [ConnectedSpace B]

namespace LineCocycle

variable {ι : Type*} (L : LineCocycle ℂ B ι)

/-- On a compact connected Hausdorff curve, the exponential first Chern class evaluates to the
negative of the degree on `TauCeti.complexFundamentalClass B`. That class is the negative of
`curveFundamentalClass B`, on which the value is the degree, by
`chernPeriods_curveFundamentalClass`. -/
theorem chernPeriods_complexFundamentalClass :
    L.chernPeriods (complexFundamentalClass B) = -L.degree := by
  have h := (chernPeriods_eq_mul_degree_iff (complexFundamentalClass B) (-1)).mpr
    CurveDivisor.chernPeriods_point_complexFundamentalClass L.centered
  unfold chernPeriods at h ⊢
  rwa [L.centeredIso.firstChern_eq, L.centeredIso.degree_eq, neg_one_mul] at h

/-- Evaluation on the negative of TauCeti's fundamental class. The class is
`curveFundamentalClass B`. -/
theorem chernPeriods_neg_complexFundamentalClass :
    L.chernPeriods (-complexFundamentalClass B) = L.degree := by
  erw [map_neg, chernPeriods_complexFundamentalClass, neg_neg]

/-- The first Chern class evaluates to the degree on the fundamental class of the curve. -/
theorem chernPeriods_curveFundamentalClass :
    L.chernPeriods (curveFundamentalClass B) = L.degree :=
  L.chernPeriods_neg_complexFundamentalClass

end LineCocycle

end ComplexGeometry
