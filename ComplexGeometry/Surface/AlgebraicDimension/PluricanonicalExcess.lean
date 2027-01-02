module

import ComplexGeometry.LineBundle.Tensor.PowerHomDimension
import ComplexGeometry.Surface.Intersection.AntiEffective
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.AlgebraicDimension.ThreeTermFormula
import ComplexGeometry.Surface.Intersection.NegativePower
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# The top cohomology term in the lower estimate for plurigenera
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
  (hn : ¬ (canonicalLine E M).IsTorsion)


include ha h hn

/-- A single point-indexed witness suffices for all positive degrees.
The dimension comparison is in the direction needed by Riemann–Roch. -/
theorem second_pluricanonical_or_excess :
    (∀ m : ℕ, 2 ≤ m → finrank ℂ (((canonicalLine E M).power m).cohomology 2) = 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases h.negative_powers_or_second_excess ha hn with hv | he
  · by_cases he : ∃ m : ℕ, 2 ≤ m ∧ 0 < finrank ℂ (((canonicalLine E M).power m).cohomology 2)
    · obtain ⟨m,hm,hp⟩ := he
      right
      apply exists_centered_second_excess (L := (canonicalLine E M).power m)
      rwa [finrank_homLine_power_self, hv _ (by omega)]
    exact Or.inl (fun m hm ↦ Nat.eq_zero_of_not_pos fun hp ↦ he ⟨m,hm,hp⟩)
  exact Or.inr he

theorem plurigenus_estimate_or_excess :
    (∀ m : ℕ, 2 ≤ m → (m : ℤ) * (m - 1) * canonicalSquare M d +
        2 * (1 - finrank ℂ (holomorphicCohomology E M 1) +
          finrank ℂ (holomorphicCohomology E M 2) : ℤ) ≤
        2 * (plurigenus E M m : ℤ)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases second_pluricanonical_or_excess ha h hn with hv | he
  · left
    intro m hm
    simpa only [hv m hm, Nat.cast_zero, add_zero, canonicalSquare] using
      plurigenus_estimate_with_second_cohomology d ha m
  exact Or.inr he

end ComplexGeometry.LineCocycle
