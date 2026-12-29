module

public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import Mathlib.Analysis.Analytic.Order

/-!
# A transverse coordinate at a zero of a vector field

The change of frame need only be continuous at the zero.
The order is measured in the remaining complex coordinate.
-/

@[expose] public noncomputable section

open Filter Function Module
open scoped Manifold ContDiff Topology ENat

namespace ComplexGeometry

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- In a holomorphic coordinate system at a zero, a continuous
change of frame reduces the field to a one-variable germ and
the second coordinate. The change of frame is invertible at the zero. -/
def SurfaceZero (V : ∀ y : X, TangentSpace 𝓘(ℂ, E) y) (x : X) (m : ℕ) : Prop :=
  let t₀ := chartAt E x x
  ∃ (A : E → (ℂ × ℂ →L[ℂ] E)) (u : E → ℂ × ℂ) (g : ℂ → ℂ),
    ContinuousAt A t₀ ∧ Bijective (A t₀) ∧
    AnalyticAt ℂ u t₀ ∧ u t₀ = 0 ∧ Bijective (fderiv ℂ u t₀) ∧
    AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ analyticOrderAt g 0 = (m : ℕ∞) ∧
    (fun y ↦ modelDifferential E E (chartAt E x) y (V y)) =ᶠ[𝓝 x]
      fun y ↦ A (chartAt E x y) (g (u (chartAt E x y)).1, (u (chartAt E x y)).2)

end ComplexGeometry
