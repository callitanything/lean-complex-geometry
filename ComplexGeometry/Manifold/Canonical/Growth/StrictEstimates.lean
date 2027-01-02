module

import ComplexGeometry.Manifold.Canonical.Growth.GrowthCriterion
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension

/-!
# Strict real bounds for plurigenera and uniqueness of the exponent
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped ENat

theorem eventually_strict_of_shifted_growth {P : ℕ → ℕ} {k : ℕ}
    (h : ∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      (m + 1) ^ k ≤ B * P m ∧ P m ≤ C * (m + 1) ^ k) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ m : ℕ in atTop,
      a * (m : ℝ) ^ k < P m ∧ (P m : ℝ) < b * (m : ℝ) ^ k := by
  obtain ⟨B,C,hB,hC,h⟩ := h
  refine ⟨1 / ((B : ℝ) + 1), C * 2 ^ k + 1, by positivity, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with m hm hm'
  have hp : 0 < P m := pos_of_mul_pos_right ((by positivity : 0 < (m + 1) ^ k).trans_le hm.1)
    (Nat.zero_le B)
  constructor
  · rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity), mul_comm (P m : ℝ)]
    have he : m ^ k < (B + 1) * P m := by
      rw [add_mul, one_mul]
      exact ((Nat.pow_le_pow_left (Nat.le_succ m) k).trans hm.1).trans_lt (Nat.lt_add_of_pos_right hp)
    exact_mod_cast he
  · have he : P m < (C * 2 ^ k + 1) * m ^ k := by
      rw [add_mul, one_mul, mul_assoc, ← mul_pow]
      exact (hm.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show m + 1 ≤ 2 * m by omega) k))).trans_lt
        (Nat.lt_add_of_pos_right (by positivity))
    exact_mod_cast he

private theorem exponent_le_of_eventual_lt {a b : ℝ} {r s : ℕ} (ha : 0 < a)
    (h : ∀ᶠ m : ℕ in atTop, a * (m : ℝ) ^ r < b * (m : ℝ) ^ s) : r ≤ s := by
  by_contra! hn
  obtain ⟨n,hn'⟩ := exists_nat_gt (b / a)
  obtain ⟨m,hm,hm'⟩ := (h.and (eventually_gt_atTop n)).exists
  have hp : 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hb : b ≤ a * (m : ℝ) := (div_le_iff₀' ha).mp (hn'.le.trans (by exact_mod_cast hm'.le))
  apply hm.not_ge
  calc
    _ ≤ a * m * (m : ℝ) ^ s := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = a * (m : ℝ) ^ (s + 1) := by rw [pow_succ', mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hn) ha.le

theorem eq_exponent_of_strict_growth {P : ℕ → ℕ} {k l : ℕ} {a b c d : ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (h : ∀ᶠ m : ℕ in atTop, a * (m : ℝ) ^ k < P m ∧ (P m : ℝ) < b * (m : ℝ) ^ k)
    (g : ∀ᶠ m : ℕ in atTop, c * (m : ℝ) ^ l < P m ∧ (P m : ℝ) < d * (m : ℝ) ^ l) : k = l :=
  le_antisymm (exponent_le_of_eventual_lt (b := d) ha ((h.and g).mono
    fun _ hm ↦ hm.1.1.trans hm.2.2)) (exponent_le_of_eventual_lt (b := b) hc ((h.and g).mono
    fun _ hm ↦ hm.2.1.trans hm.1.2))

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]

/-- A two-sided estimate in every sufficiently large degree determines
the exponent on any compact connected complex manifold. -/
theorem kodairaDimension_eq_of_strict_growth {k : ℕ}
    (h : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ m : ℕ in atTop,
      a * (m : ℝ) ^ k < plurigenus E M m ∧ (plurigenus E M m : ℝ) < b * (m : ℝ) ^ k) :
    kodairaDimension E M = (k : WithBot ℕ∞) := by
  obtain ⟨a,b,ha,_,h⟩ := h
  have hp : ∀ᶠ m : ℕ in atTop, 0 < plurigenus E M m := by
    filter_upwards [h] with m hm
    exact_mod_cast (lt_of_le_of_lt (by positivity) hm.1 : (0 : ℝ) < plurigenus E M m)
  have hne : kodairaDimension E M ≠ ⊥ := by
    intro he
    obtain ⟨m,hm,hm'⟩ := (hp.and (eventually_gt_atTop 0)).exists
    exact hm.ne' ((kodairaDimension_eq_bot_iff E M).mp he m hm')
  obtain ⟨l,_,hl⟩ := exists_nat_kodairaDimension E M hne
  obtain ⟨B,C,hB,hC,hu⟩ := plurigenera_two_sided E M hl
  obtain ⟨c,d,hc,_,hg⟩ := eventually_strict_of_shifted_growth (P := plurigenus E M) (k := l)
    ⟨B,C,hB,hC,hp.mono (fun m hm ↦ ⟨(hu m).2 hm,(hu m).1⟩)⟩
  rw [eq_exponent_of_strict_growth ha hc h hg,hl]

end ComplexGeometry
