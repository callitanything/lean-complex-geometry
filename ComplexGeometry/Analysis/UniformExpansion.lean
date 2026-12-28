module

public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Complex.Basic

/-!
# Uniform bounds after moving the centre of expansion

The sum over all choices of the variables used for the translation
majorizes each translated coefficient on a smaller ball.
-/

@[expose] public noncomputable section

open Function Finset
open scoped Topology NNReal ENNReal
open Filter

namespace ComplexGeometry.SeriesMajorant

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem uniform_changeOrigin (p : FormalMultilinearSeries ℂ V W) {r s : ℝ≥0}
    (hrs : (r + s : ℝ≥0∞) < p.radius) :
    ∃ B : ℝ≥0, ∀ v : V, ‖v‖₊ ≤ r → ∀ k : ℕ, ‖p.changeOrigin v k‖₊ * s ^ k ≤ B := by
  have hr : (r : ℝ≥0∞) < p.radius := (le_add_right le_rfl).trans_lt hrs
  have hs := NNReal.summable_sigma.mp (p.changeOriginSeries_summable_aux₁ hrs)
  refine ⟨_,fun v hv k ↦ le_trans ?_ (hs.2.le_tsum' k)⟩
  have hv' : (‖v‖₊ : ℝ≥0∞) < p.radius := (ENNReal.coe_le_coe.mpr hv).trans_lt hr
  refine (mul_le_mul_of_nonneg_right (p.nnNorm_changeOrigin_le k hv') (show 0 ≤ s^k from bot_le)).trans ?_
  rw [← NNReal.tsum_mul_right]
  apply Summable.tsum_le_tsum _ _ (hs.1 k)
  · intro t
    dsimp only
    gcongr
  · exact (p.changeOriginSeries_summable_aux₂ hv' k).mul_right _

theorem local_expansion [CompleteSpace W] {f : V → W} {x : V} (h : AnalyticAt ℂ f x) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ y in 𝓝 x, ∃ p : FormalMultilinearSeries ℂ V W,
      HasFPowerSeriesAt f p y ∧ ∀ n : ℕ, ‖p n‖ ≤ D * D ^ n := by
  obtain ⟨p,t,hp⟩ := h
  obtain ⟨r,hr,hrt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  obtain ⟨s,hs,hst⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hrt
  obtain ⟨B,hB⟩ := uniform_changeOrigin p (hst.trans_le hp.r_le)
  let D := max (max 1 (B : ℝ)) (s : ℝ)⁻¹
  have hD : 1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨D,hD,?_⟩
  filter_upwards [Metric.ball_mem_nhds x (show (0 : ℝ) < r from ENNReal.coe_pos.mp hr)]
    with y hy
  have hv : ‖y-x‖₊ ≤ r := by
    change ‖y-x‖ ≤ (r : ℝ)
    rw [Metric.mem_ball,dist_eq_norm] at hy
    exact hy.le
  have he := hp.changeOrigin ((ENNReal.coe_le_coe.mpr hv).trans_lt hrt)
  rw [add_sub_cancel] at he
  refine ⟨_,he.hasFPowerSeriesAt,fun n ↦ ?_⟩
  have hc : ‖p.changeOrigin (y-x) n‖ * (s : ℝ) ^ n ≤ B := by exact_mod_cast hB _ hv n
  calc
    _ ≤ (B : ℝ) * (s : ℝ)⁻¹ ^ n := by
      rw [inv_pow,← div_eq_mul_inv]
      exact (le_div_iff₀ (pow_pos (show (0 : ℝ) < s from hs) _)).mpr hc
    _ ≤ _ := by
      have hb : (B : ℝ) ≤ D := (le_max_right _ _).trans (le_max_left _ _)
      have hs' : (s : ℝ)⁻¹ ≤ D := le_max_right _ _
      gcongr

end ComplexGeometry.SeriesMajorant
