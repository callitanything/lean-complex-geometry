module

import ComplexGeometry.Surface.MinimalModel.CanonicalDegrees
import ComplexGeometry.Surface.Intersection.MovingSquare
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
import ComplexGeometry.Manifold.Canonical.Growth.Comparison
import ComplexGeometry.Manifold.Canonical.Growth.TaylorBound
import ComplexGeometry.Surface.AlgebraicDimension.CanonicalGrowth
import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod

/-!
# Positive canonical square on a minimal surface of nonnegative Kodaira dimension
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable (hm : IsMinimalSurface E M)

theorem IsMinimalSurface.canonicalSquare_pos_of_kodairaDimension_two
    (hk : kodairaDimension E M = 2) : 0 < canonicalSquare M hm.dimension := by
  have hn : kodairaDimension E M ≠ ⊥ := kodairaDimension_nonneg_iff.mp (by rw [hk]; norm_num)
  obtain ⟨m, hm', s, hs, hi⟩ := (nat_le_kodairaDimension_iff_independent_ratios E M 2).mp
    (by simpa using hk.ge)
  change Fin 3 → ((canonicalLine E M).power m).sections at s
  have hp := IsNefOnCurves.positive_square_of_independent_ratios
    (L := (canonicalLine E M).power m) (s := s 0) ((hm.canonical_isNefOnCurves hn).power m)
    hs (fun i : Fin 2 ↦ s i.succ) hi
  rw [intersectionNumber_power_left, intersectionNumber_power_right] at hp
  have hpos := (Int.natCast_pos.mpr hm').le
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp hpos) hpos

theorem IsMinimalSurface.kodairaDimension_eq_two_iff
    (hn : kodairaDimension E M ≠ ⊥) :
    kodairaDimension E M = 2 ↔ 0 < canonicalSquare M hm.dimension :=
  ⟨hm.canonicalSquare_pos_of_kodairaDimension_two,
    kodairaDimension_eq_two_of_canonicalSquare_pos hm.dimension hn⟩

theorem IsMinimalSurface.canonicalSquare_eq_zero_iff
    (hn : kodairaDimension E M ≠ ⊥) :
    canonicalSquare M hm.dimension = 0 ↔ kodairaDimension E M < 2 := by
  have hle : kodairaDimension E M ≤ 2 := by
    simpa [hm.dimension] using kodairaDimension_le_finrank E M
  refine ⟨fun hz ↦ hle.lt_of_ne fun he ↦ ?_,
    hm.canonicalSquare_eq_zero_of_kodairaDimension_lt_two hn⟩
  exact (hm.canonicalSquare_pos_of_kodairaDimension_two he).ne hz.symm

end ComplexGeometry
