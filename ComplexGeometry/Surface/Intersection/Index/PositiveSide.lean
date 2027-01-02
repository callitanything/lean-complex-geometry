module

import ComplexGeometry.Surface.Intersection.Index.EffectiveGrowth
import ComplexGeometry.Surface.Intersection.SectionTest
import ComplexGeometry.Surface.Intersection.Index.PositiveOrthogonal
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.Intersection.MemberEstimate
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# The effective side of a line of positive square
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
variable (hx : algebraicDimension E M = 2) (h : A.IsNefOnCurves d)
  (hl : 0 < L.intersectionNumber d L)

include h hx hl

theorem IsNefOnCurves.quadratic_growth_or_excess (hp : 0 < A.intersectionNumber d L) :
    (∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (n + 1) ^ 2 ≤ B * finrank ℂ (L.power n).sections ∧
        finrank ℂ (L.power n).sections ≤ C * (n + 1) ^ 2) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases h.positive_square_or_excess hx hl hp with h₀ | he
  · obtain ⟨m,hm,hp⟩ := ((eventually_gt_atTop (0 : ℕ)).and h₀).exists
    have := nontrivial_of_finrank_pos hp
    obtain ⟨s,hs⟩ := exists_ne (0 : (L.power m).sections)
    exact Or.inl (quadratic_power_of_effective hl hm hs)
  exact Or.inr he

/-- The two alternatives are distinguished by the sign against
a line of positive square passing the curve test. -/
theorem IsNefOnCurves.positive_side_or_excess (ha : 0 < A.intersectionNumber d A) :
    (0 < A.intersectionNumber d L ∧ (∀ n : ℤ, n < 0 → finrank ℂ (L.power n).sections = 0) ∧
      (∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (n + 1) ^ 2 ≤ B * finrank ℂ (L.power n).sections ∧
        finrank ℂ (L.power n).sections ≤ C * (n + 1) ^ 2)) ∨
    (A.intersectionNumber d L < 0 ∧ (∀ n : ℤ, 0 < n → finrank ℂ (L.power n).sections = 0) ∧
      (∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (n + 1) ^ 2 ≤ B * finrank ℂ (L.power (-(n : ℤ))).sections ∧
        finrank ℂ (L.power (-(n : ℤ))).sections ≤ C * (n + 1) ^ 2)) ∨
    ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases lt_trichotomy 0 (A.intersectionNumber d L) with hp | hz | hn
  · rcases h.quadratic_growth_or_excess hx hl hp with hg | he
    · refine Or.inl ⟨hp, fun n hn ↦ h.finrank_zero_of_neg ?_, hg⟩
      rw [intersectionNumber_power_right]
      exact mul_neg_of_neg_of_pos hn hp
    exact Or.inr (Or.inr he)
  · exact Or.inr (Or.inr ((orthogonal_nonpos_or_excess hx ha hz.symm).resolve_left hl.not_ge))
  right
  have hi : 0 < (L.power (-1)).intersectionNumber d (L.power (-1)) := by
    simpa only [intersectionNumber_power_left, intersectionNumber_power_right, neg_one_mul, neg_neg]
      using hl
  have hd : 0 < A.intersectionNumber d (L.power (-1)) := by
    rwa [intersectionNumber_power_right, neg_one_mul, neg_pos]
  rcases h.quadratic_growth_or_excess hx hi hd with hg | he
  · refine Or.inl ⟨hn, fun n hp ↦ h.finrank_zero_of_neg ?_, ?_⟩
    · rw [intersectionNumber_power_right]
      exact mul_neg_of_pos_of_neg hp hn
    obtain ⟨B,C,hB,hC,hh⟩ := hg
    refine ⟨B,C,hB,hC,?_⟩
    filter_upwards [hh] with n hh
    rwa [power_power, neg_one_mul] at hh
  exact Or.inr he

end ComplexGeometry.LineCocycle
