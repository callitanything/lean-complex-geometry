module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# A real period and a dilation on the upper half-plane
-/

public section

namespace ComplexGeometry

/-- Conjugating the translation by the dilation produces nonzero periods
tending to zero. A nontrivial multiplier then forces vanishing. -/
theorem eq_zero_of_dilation_period {f : ℂ → ℂ}
    (hf : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ f w)
    {a b : ℝ} {c : ℂ} (ha : 1 < a) (hb : b ≠ 0) (hc : c ≠ 0) (hc' : c ≠ 1)
    (hs : ∀ w : ℂ, 0 < w.im → f (a * w) = c * f w)
    (ht : ∀ w : ℂ, 0 < w.im → f (w + b) = f w) :
    ∀ w : ℂ, 0 < w.im → f w = 0 := by
  have ha0 : 0 < a := by linarith
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ha0)
  have hp (k : ℕ) (w : ℂ) (hw : 0 < w.im) :
      f ((a : ℂ) ^ k * w) = c ^ k * f w := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hi : 0 < (((a : ℂ) ^ k) * w).im := by
        rw [← Complex.ofReal_pow]
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos (pow_pos ha0 k) hw
      rw [pow_succ', mul_assoc, hs _ hi, ih, pow_succ', mul_assoc]
  have hperiod (k : ℕ) (w : ℂ) (hw : 0 < w.im) :
      f (w + (b / a ^ k : ℝ)) = f w := by
    have hpos : 0 < (w + (b / a ^ k : ℝ)).im := by
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
      exact hw
    have hpow : (a : ℂ) ^ k ≠ 0 := pow_ne_zero _ hac
    have hscale : (a : ℂ) ^ k * (w + (b / a ^ k : ℝ)) =
        (a : ℂ) ^ k * w + b := by
      push_cast
      field_simp
    have hh := hp k (w + (b / a ^ k : ℝ)) hpos
    have hi : 0 < (((a : ℂ) ^ k) * w).im := by
      rw [← Complex.ofReal_pow]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos (pow_pos ha0 k) hw
    rw [hscale, ht _ hi, hp k w hw] at hh
    exact mul_left_cancel₀ (pow_ne_zero _ hc) hh.symm
  intro w hw
  let U : Set ℂ := {z | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := by
    apply Convex.isPreconnected
    exact (convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm
  have han : AnalyticOnNhd ℂ f U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro z hz
    exact (hf z hz).differentiableWithinAt
  have hlimR : Filter.Tendsto (fun k : ℕ ↦ b / a ^ k) Filter.atTop (nhds 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr ha0.le)
      ((inv_lt_one₀ ha0).mpr ha)).const_mul b
    simpa [div_eq_mul_inv, inv_pow] using hh
  have hlimC : Filter.Tendsto (fun k : ℕ ↦ ((b / a ^ k : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hlimR
  have hlim : Filter.Tendsto (fun k : ℕ ↦ w + (b / a ^ k : ℝ)) Filter.atTop (nhds w) := by
    simpa using tendsto_const_nhds.add hlimC
  have hclose : w ∈ closure ({z | f z = f w} \ {w}) := by
    apply mem_closure_of_tendsto hlim
    apply Filter.Eventually.of_forall
    intro k
    constructor
    · exact hperiod k w hw
    · simp only [Set.mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
      exact div_ne_zero hb (pow_ne_zero _ (ne_of_gt ha0))
  have hconst := han.eqOn_of_preconnected_of_mem_closure analyticOnNhd_const hUc hw hclose
  have hw' : (a * w).im > 0 := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos ha0 hw
  have heq : f (a * w) = f w := hconst hw'
  have hh := hs w hw
  rw [heq] at hh
  have : (c - 1) * f w = 0 := by rw [sub_mul, one_mul, ← hh, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc')

end ComplexGeometry
