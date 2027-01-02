module

import ComplexGeometry.Surface.Classification.PositiveGrowth
import ComplexGeometry.Manifold.Canonical.Growth.StrictEstimates
public import ComplexGeometry.Surface.Classification.AnalyticClasses
import ComplexGeometry.Surface.Classification.ProperlyElliptic
import ComplexGeometry.Manifold.Canonical.Ring.GrowthMultiples

/-!
# The positive cases of the plurigenus growth criterion for surfaces
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped ENat

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]

variable (d : finrank ℂ E = 2)
include d

/-- BHPV I.7.2, p. 29, for surfaces and a positive exponent.
The quantifier ranges over all sufficiently large integers. -/
theorem kodairaDimension_eq_iff_strict_growth_of_surface {k : ℕ} (hp : 0 < k) :
    kodairaDimension E M = (k : WithBot ℕ∞) ↔
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ m : ℕ in atTop,
        a * (m : ℝ) ^ k < plurigenus E M m ∧ (plurigenus E M m : ℝ) < b * (m : ℝ) ^ k :=
  ⟨fun hk ↦ eventually_strict_of_shifted_growth
    (eventually_plurigenera_two_sided_of_surface d hp hk), kodairaDimension_eq_of_strict_growth⟩

theorem isProperlyEllipticSurface_iff_linear_growth :
    IsProperlyEllipticSurface E M ↔
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ m : ℕ in atTop,
        a * m < (plurigenus E M m : ℝ) ∧ (plurigenus E M m : ℝ) < b * m := by
  have hS : IsCompactComplexSurface E M :=
    ⟨inferInstance,inferInstance,inferInstance,inferInstance,d⟩
  rw [isProperlyEllipticSurface_iff, and_iff_right hS]
  simpa only [Nat.cast_one, pow_one] using
    (kodairaDimension_eq_iff_strict_growth_of_surface (M := M) d (k := 1) Nat.one_pos)

end ComplexGeometry
