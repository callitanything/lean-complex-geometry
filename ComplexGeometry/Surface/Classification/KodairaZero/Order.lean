module

import ComplexGeometry.Surface.Classification.KodairaZero.BettiEquality
import ComplexGeometry.Surface.Classification.KodairaZero.CanonicalOrder
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.Canonical.Ring.Order
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Surface.AlgebraicDimension.Zero.SerreComparison
import ComplexGeometry.Surface.Intersection.Curvature.Periods
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Real periods and the order of the canonical line
-/

@[expose] public noncomputable section

open Function Set ComplexGeometry Module ComplexGeometry.LineCocycle
open scoped ContDiff Manifold
open ComplexGeometry.SurfaceAnalysis

namespace ComplexGeometry

set_option maxHeartbeats 2200000
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

theorem firstBetti_eq_twice_irregularity_of_algebraicDimension_two (d : finrank ℂ E = 2) (ha : algebraicDimension E M = 2) :
    firstBettiNumber M = ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) := by
  rcases firstBetti_eq_twice_irregularity_or_obstruction d ha with h | ⟨A,hA,hb⟩
  · exact h
  exact (not_lt_of_ge (Curvature.full_periods_of_positive_square A hA) hb).elim

theorem IsMinimalSurface.pluricanonical_ne_zero_of_kodaira_zero (hm : IsMinimalSurface E M)
    (hk : kodairaDimension E M = 0) (ha : algebraicDimension E M = 2)
    {m : ℕ} (hp : 0 < m) {s : ((canonicalLine E M).power m).sections}
    (hs : s ≠ 0) (x : M) : s.val x ≠ 0 := by
  intro h
  rcases hm.obstruction_of_pluricanonical_zero hk ha hp hs ⟨x,h⟩ with
    ⟨A,hA,hb⟩ | ⟨J,hJ⟩
  · exact not_lt_of_ge (Curvature.full_periods_of_positive_square A hA) hb
  exact hJ ((image_numbers hm.dimension M).2.2 M J).symm

theorem IsMinimalSurface.canonicalOrder_pos_of_kodaira_zero (hm : IsMinimalSurface E M)
    (hk : kodairaDimension E M = 0) (ha : algebraicDimension E M = 2) :
    0 < canonicalOrder E M := by
  rcases hm.canonicalOrder_pos_of_kodairaDimension_zero_or_obstruction hk ha with
    h | ⟨A,hA,hb⟩ | ⟨J,hJ⟩
  · exact h
  · exact (not_lt_of_ge (Curvature.full_periods_of_positive_square A hA) hb).elim
  exact (hJ ((image_numbers hm.dimension M).2.2 M J).symm).elim

end ComplexGeometry
