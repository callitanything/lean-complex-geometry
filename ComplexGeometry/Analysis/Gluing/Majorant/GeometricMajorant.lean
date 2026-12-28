module

public import ComplexGeometry.Analysis.Gluing.Majorant.MajorantSequence

/-!
# An exponential bound on the coefficients of the majorant

Fix a small upper bound on the sum first. Then choose the radius to
control the first-order term.
-/

@[expose] public noncomputable section

open Function Finset
open scoped Topology NNReal ENNReal

namespace ComplexGeometry.SeriesMajorant

variable {M K R : ℝ} {a : ℕ → ℝ}

theorem small_radius (hM : 1 ≤ M) (hK : 1 ≤ K) (hR : 1 ≤ R) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ s ≤ 1 ∧ R * s ≤ 1 / 2 ∧
      M * r + K * (2 * (R * s)^2) ≤ s := by
  have hm := one_pos.trans_le hM
  have hk := one_pos.trans_le hK
  have hr := one_pos.trans_le hR
  have hkr := one_le_mul_of_one_le_of_one_le hK hR
  have hkr' := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hR : 1 ≤ R^2)
  let s := 1 / (4 * K * R^2)
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨s / (2 * M),s,by positivity,hs,?_,?_,?_⟩
  · exact div_le_one_of_le₀ (by linarith) (by positivity)
  · have ht : 2 * R ≤ 4 * K * R^2 := by nlinarith [mul_le_mul_of_nonneg_right hkr hr.le]
    dsimp [s]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · apply le_of_eq
    dsimp [s]
    field_simp
    ring

theorem Majorizes.geometric (h : Majorizes M K R a)
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hR : 1 ≤ R) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n, a n ≤ D ^ n := by
  obtain ⟨r,s,hr,hs,hs',hh,hb⟩ := small_radius hM hK hR
  have hm := zero_le_one.trans hM
  have hk := zero_le_one.trans hK
  have hR' := zero_le_one.trans hR
  refine ⟨max 1 r⁻¹,le_max_left _ _,?_⟩
  intro n
  rcases n.eq_zero_or_pos with hn | hn
  · simp [hn,h.zero]
  have hle : a n * r ^ n ≤ 1 := by
    refine le_trans ?_ ((h.partial_bound hm hk hR' hs.le hr.le hh hb n).trans hs')
    exact single_le_sum (f := fun k ↦ a k * r ^ k)
      (fun k _ ↦ mul_nonneg (h.nonneg hm hk hR' k) (pow_nonneg hr.le k))
      (mem_Icc.mpr ⟨hn,le_rfl⟩)
  calc
    _ ≤ r⁻¹ ^ n := by rw [inv_pow,← one_div,le_div_iff₀ (pow_pos hr _)]; exact hle
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (le_max_right _ _) n

end ComplexGeometry.SeriesMajorant
