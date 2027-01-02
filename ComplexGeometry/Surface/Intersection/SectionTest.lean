module

import ComplexGeometry.Surface.Intersection.NegativePower
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.AlgebraicDimension.ThreeTermFormula
import ComplexGeometry.Surface.Intersection.MemberEstimate

/-!
# A section test on the positive side of a curve inequality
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
variable {ι μ : Type*} {L : LineCocycle E M ι} {A : LineCocycle E M μ}
  {d : finrank ℂ E = 2}

/-- When the dual system has negative degree against a test class,
a deficit of sections forces failure of the top degree comparison. -/
theorem IsNefOnCurves.section_bound_or_excess (h : A.IsNefOnCurves d)
    (ha : algebraicDimension E M = 2)
    (hp : A.intersectionNumber d (canonicalLine E M) < A.intersectionNumber d L) :
    L.intersectionNumber d L - (canonicalLine E M).intersectionNumber d L +
      2 * (1 - finrank ℂ (holomorphicCohomology E M 1) + finrank ℂ (holomorphicCohomology E M 2) : ℤ) ≤
        2 * (finrank ℂ L.sections : ℤ) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases hz : finrank ℂ (L.cohomology 2) = 0
  · have hr := surfaceRiemannRoch_three_terms_of_algebraicDimension_two d ha L
    left
    omega
  right
  apply exists_centered_second_excess (L := L)
  rw [h.finrank_zero_of_neg (by rw [intersectionNumber_homLine_right]; exact sub_neg.mpr hp)]
  exact Nat.pos_of_ne_zero hz

theorem IsNefOnCurves.positive_square_or_excess (h : A.IsNefOnCurves d)
    (ha : algebraicDimension E M = 2) (hb : 0 < L.intersectionNumber d L)
    (hp : 0 < A.intersectionNumber d L) :
    (∀ᶠ n : ℕ in atTop, 0 < finrank ℂ (L.power n).sections) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases he : ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)
  · exact Or.inr he
  left
  obtain ⟨n,hn⟩ := exists_nat_gt (max (A.intersectionNumber d (canonicalLine E M))
    (max ((canonicalLine E M).intersectionNumber d L)
      (-2 * (1 - finrank ℂ (holomorphicCohomology E M 1) +
        finrank ℂ (holomorphicCohomology E M 2) : ℤ))))
  filter_upwards [eventually_ge_atTop n] with m hm
  have h₁ := le_mul_of_one_le_right (Int.natCast_nonneg m) hp
  have h₂ := le_mul_of_one_le_right (Int.natCast_nonneg m) hb
  have h₃ := (h.section_bound_or_excess ha (L := L.power m)
    (by rw [intersectionNumber_power_right]; omega)).resolve_right he
  rw [intersectionNumber_power_left, intersectionNumber_power_right, intersectionNumber_power_right,
    ← mul_sub] at h₃
  have h₄ := le_mul_of_one_le_right (Int.natCast_nonneg m)
    (show 1 ≤ (m : ℤ) * L.intersectionNumber d L -
      (canonicalLine E M).intersectionNumber d L by omega)
  omega

end ComplexGeometry.LineCocycle
