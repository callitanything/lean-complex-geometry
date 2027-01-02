module

public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.AlgebraicDimension.BigDivisor
import ComplexGeometry.Surface.AlgebraicDimension.QuadraticGrowth

/-!
# Positive canonical square in the presence of a pluricanonical section
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable (d : finrank ℂ E = 2)

theorem eventually_quadratic_plurigenus_of_section {m : ℕ} (hm : 0 < m)
    {s : ((canonicalLine E M).power m).sections} (hs : s ≠ 0) (hp : 0 < canonicalSquare M d) :
    ∀ᶠ n : ℕ in atTop, (n : ℤ) ^ 2 ≤ 4 * (plurigenus E M (m * n) : ℤ) := by
  let L := (canonicalLine E M).power m
  have ha : 0 < L.intersectionNumber d L := by
    unfold L
    rw [intersectionNumber_power_left, intersectionNumber_power_right]
    exact mul_pos (by positivity) (mul_pos (by positivity) hp)
  filter_upwards [eventually_quadratic_twist d (trivial E M) (L.dense_nonzero hs) ha]
    with n hn
  rw [(L.power n).trivialTensor.finrank_eq] at hn
  unfold L at hn
  rw [power_power, canonicalLine_sections, ← Nat.cast_mul] at hn
  exact hn

/-- No minimality, projectivity or duality hypothesis. -/
theorem kodairaDimension_eq_two_of_canonicalSquare_pos
    (hk : kodairaDimension E M ≠ ⊥) (hp : 0 < canonicalSquare M d) :
    kodairaDimension E M = 2 := by
  have S : IsCompactComplexSurface E M :=
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, d⟩
  obtain ⟨m, hm, _, hs⟩ := kodairaDimension_ne_bot_iff_exists_section.mp hk
  apply S.kodairaDimension_eq_two_of_quadratic (a := 1) (b := 0) (c := 4) (d := m)
    (by decide)
  apply Filter.Eventually.frequently
  filter_upwards [eventually_quadratic_plurigenus_of_section d hm hs hp] with n hn
  rw [one_mul, Nat.cast_ofNat]
  nlinarith [Int.natCast_nonneg n]

theorem canonicalSquare_nonpos_of_kodairaDimension_lt_two
    (hk : kodairaDimension E M ≠ ⊥) (hl : kodairaDimension E M < 2) :
    canonicalSquare M d ≤ 0 :=
  le_of_not_gt fun hp ↦ hl.ne (kodairaDimension_eq_two_of_canonicalSquare_pos d hk hp)

end ComplexGeometry
