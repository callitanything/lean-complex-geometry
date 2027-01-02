module

import ComplexGeometry.Surface.Elliptic.Classification.CanonicalTest
import ComplexGeometry.Surface.Intersection.EllipticPencil
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# The canonical curve test in the presence of an isotropic system
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
  (ha : algebraicDimension E M = 2)
  (h : (canonicalLine E M).IsNefOnCurves d)
  (hk : kodairaDimension E M = ⊥)
variable {ι : Type*} {L : LineCocycle E M ι}

include ha h hk

/-- A moving power of a line of square zero passing the curve test
cannot have zero canonical degree in the remaining case. -/
theorem IsNefOnCurves.canonical_intersection_pos_of_nef_of_bot (g : L.IsNefOnCurves d)
    (hz : L.intersectionNumber d L = 0) {n : ℕ} (hr : 1 < finrank ℂ (L.power n).sections) :
    0 < (canonicalLine E M).intersectionNumber d L := by
  have := nontrivial_of_finrank_pos (zero_lt_one.trans hr)
  obtain ⟨s,hs⟩ := exists_ne (0 : (L.power n).sections)
  have hi := h.intersection_nonneg (dense_nonzero hs)
  by_contra! he
  have hn := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) he
  have h₀ := hi.antisymm' (show (canonicalLine E M).intersectionNumber d (L.power n) ≤ 0 by
    rwa [intersectionNumber_power_right])
  have hs' : (L.power n).intersectionNumber d (L.power n) = 0 := by
    rw [intersectionNumber_power_left, intersectionNumber_power_right, hz, mul_zero, mul_zero]
  have ht := isEllipticSurface_of_isotropic_system d h h₀ (g.power n) hs' hr
  exact ht.kodairaDimension_ne_bot_of_nef ha h hk

end ComplexGeometry.LineCocycle
