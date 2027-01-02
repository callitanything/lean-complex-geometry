module

import ComplexGeometry.Curve.Topology.CurveBetti
import ComplexGeometry.Curve.Topology.CurveHomology
import ComplexGeometry.Sheaf.Comparison.Real.IrregularityBound
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The genus of a curve dominated with connected regular fibers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped ENat

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [Nontrivial B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))

include hp hs hc in
theorem curveGenus_le_irregularity :
    curveGenus B ≤ finrank ℂ (holomorphicCohomology E X 1) := by
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  have := hs.connectedSpace hp.continuous
  have hb := firstBettiNumber_le_curve hp hs hc
  rw [firstBettiNumber_eq_two_mul_curveGenus] at hb
  have hu : firstBettiNumber X ≤ ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) :=
    firstBetti_le_twice_irregularity E X
  have hn : 2 * curveGenus B ≤ 2 * finrank ℂ (holomorphicCohomology E X 1) := by
    exact_mod_cast hb.trans hu
  omega

end ComplexGeometry
