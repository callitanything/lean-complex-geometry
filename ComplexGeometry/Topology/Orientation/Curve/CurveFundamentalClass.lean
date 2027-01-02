module

public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The fundamental class of a compact curve

The local boundary of `TauCeti.complexFundamentalClass` is clockwise, by
`Singular.chartBoundary_complexFundamentalClass`. The class defined here is its negative, so
its local boundary is counterclockwise, by `Singular.chartBoundary_curveFundamentalClass`. On
a connected curve the period of a closed two-form on it is the integral for the complex
orientation, by `deRhamPeriod_curveFundamentalClass`.
-/

@[expose] public noncomputable section

open TauCeti
open scoped Manifold ContDiff

namespace ComplexGeometry

open Singular

variable (B : Type) [TopologicalSpace B] [T2Space B] [CompactSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ,ℂ) 1 B]

/-- The fundamental class of a compact curve for the complex orientation. Its local boundary
is counterclockwise. -/
def curveFundamentalClass : IntegralHomology B 2 := -complexFundamentalClass B

/-- The two fundamental classes are negatives of each other. -/
theorem curveFundamentalClass_eq_neg :
    curveFundamentalClass B = -(complexFundamentalClass B : IntegralHomology B 2) := rfl

end ComplexGeometry
