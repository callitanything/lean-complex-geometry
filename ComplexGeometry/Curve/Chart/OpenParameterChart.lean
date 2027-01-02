module

import ComplexGeometry.Curve.Chart.CurveParameterChart
import ComplexGeometry.Manifold.Open.OpenRestriction
public import ComplexGeometry.Curve.Chart.CurveParameter
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Centered parameters on open subsets of curve charts
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

theorem isLocalDiffeomorphAt_openCurveParameter {B : Type*} [TopologicalSpace B]
    [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] {b : B} {U : Opens B}
    (hU : (U : Set B) ⊆ (chartAt ℂ b).source) (x : U) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun y : U ↦ curveParameter b y.val) x := by
  exact (isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := ℂ) U x).comp _ _
    (isLocalDiffeomorphAt_curveParameter (hU x.property))

end ComplexGeometry
