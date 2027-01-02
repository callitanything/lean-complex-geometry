module

import ComplexGeometry.Curve.LinearSeries.Pullback
import ComplexGeometry.LineBundle.Modification.HartogsUnit
public import ComplexGeometry.LineBundle.Pullback.PullbackUnit
import ComplexGeometry.Fibration.Curve.CurveSurjection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Pullback of a line followed by direct image over a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] [PreconnectedSpace X]
  (hpr : IsProperMap p) (hs : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))
  {ι : Type*} (L : LineCocycle ℂ B ι)

include hs hpr hc in
/-- Pullback on sections gives the isomorphism of the line with the
direct image of its pullback, also across singular values. -/
theorem LineCocycle.isIso_pullbackUnit_of_curve : IsIso (L.pullbackUnit hp) := by
  exact L.isIso_pullbackUnit_of_bijective hp
    (L.bijective_pullbackOn_curve hp (isOpenMap_of_surjective_to_curve hp hs) hs hpr hc)

end ComplexGeometry
