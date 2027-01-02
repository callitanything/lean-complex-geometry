module

public import ComplexGeometry.Analysis.Gluing.Arc.ArcSubstitution
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Analysis.Gluing.Arc.TaylorArc

/-!
# Convergence and the first jet of a bounded power series
-/

@[expose] public noncomputable section

open Function Finset
open scoped Topology NNReal ENNReal

namespace ComplexGeometry.SeriesMajorant

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {a : ℕ → V} {b : ℕ → W} {D : ℝ}

theorem arc_term_le (ha : ∀ n, ‖a n‖ ≤ D ^ n) (n : ℕ) (t : ℂ) :
    ‖t ^ n • a n‖ ≤ (‖t‖ * D) ^ n := by
  rw [norm_smul,norm_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (ha n) (by positivity)

theorem has_arc [CompleteSpace V] (hd : 0 < D) (ha : ∀ n, ‖a n‖ ≤ D ^ n) :
    HasFPowerSeriesAt (arc a).sum (arc a) 0 := by
  apply HasFPowerSeriesOnBall.hasFPowerSeriesAt ((arc a).hasFPowerSeriesOnBall _)
  let r : ℝ≥0 := ⟨D⁻¹,by positivity⟩
  have hr : (0 : ℝ≥0∞) < r := ENNReal.coe_pos.mpr (by
    change (0 : ℝ) < D⁻¹
    positivity)
  refine hr.trans_le ((arc a).le_radius_of_bound 1 fun n ↦ ?_)
  rw [arc_norm]
  change ‖a n‖ * (D⁻¹) ^ n ≤ 1
  calc
    _ ≤ D ^ n * (D⁻¹) ^ n := mul_le_mul_of_nonneg_right (ha n) (by positivity)
    _ = 1 := by rw [← mul_pow,mul_inv_cancel₀ hd.ne',one_pow]

theorem arc_zero (a : ℕ → V) : (arc a).sum 0 = a 0 := by
  rw [arc_sum,tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

theorem arc_first [CompleteSpace V] (hd : 0 < D) (ha : ∀ n, ‖a n‖ ≤ D ^ n) :
    fderiv ℂ (arc a).sum 0 1 = a 1 := by
  rw [(has_arc hd ha).fderiv_eq]
  exact arc_coeff a 1

theorem arc_norm_sum [CompleteSpace V] (hd : 0 < D) (ha : ∀ n, ‖a n‖ ≤ D ^ n)
    (h0 : a 0 = 0) {t : ℂ} (ht : ‖t‖ * D ≤ 1/2) :
    ‖(arc a).sum t‖ ≤ 2 * (‖t‖ * D) := by
  let x := ‖t‖ * D
  have hx : 0 ≤ x := by unfold x; positivity
  have h1 : x < 1 := ht.trans_lt (by norm_num)
  have h2 := summable_geometric_of_lt_one hx h1
  have h3 := Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ arc_term_le ha n t) h2
  rw [arc_sum,h3.of_norm.tsum_eq_zero_add,h0,smul_zero,zero_add]
  have hs := (summable_nat_add_iff 1).mpr h3
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  refine (hs.tsum_le_tsum (fun n ↦ arc_term_le ha (n+1) t)
    ((summable_nat_add_iff 1).mpr h2)).trans ?_
  rw [← sub_eq_of_eq_add' h2.tsum_eq_zero_add,tsum_geometric_of_lt_one hx h1,pow_zero]
  rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - x)]
  change 1 ≤ (2*x+1) * (1-x)
  nlinarith [mul_nonneg hx (sub_nonneg.mpr (show x ≤ 1/2 from ht))]

end ComplexGeometry.SeriesMajorant
