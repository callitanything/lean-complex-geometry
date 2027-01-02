module

import ComplexGeometry.Analysis.HalfPlane.HalfPlanePeriod
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# The first coordinate of an equivariant map of upper half-planes
-/

public section

namespace ComplexGeometry

theorem affine_or_const_of_dilation_translation {f : ℂ → ℂ}
    (hf : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ f w)
    (hu : ∀ w : ℂ, 0 < w.im → 0 < (f w).im)
    {a b A B U V : ℝ} (ha : 1 < a) (hb : b ≠ 0) (hA : 0 < A)
    (hs : ∀ w : ℂ, 0 < w.im → f (a * w) = A * f w + B)
    (ht : ∀ w : ℂ, 0 < w.im → f (w + b) = U * f w + V) :
    (∀ w : ℂ, 0 < w.im → f w = f Complex.I) ∨
      ∃ c d : ℝ, 0 < c ∧ ∀ w : ℂ, 0 < w.im → f w = c * w + d := by
  have ha0 : 0 < a := by linarith
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ha0)
  have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hA)
  have him (n : ℕ) (w : ℂ) (hw : 0 < w.im) :
      (f ((a : ℂ)^n * w)).im = A^n * (f w).im := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hw' : 0 < (((a : ℂ)^n) * w).im := by
        rw [← Complex.ofReal_pow, Complex.mul_im]
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos (pow_pos ha0 n) hw
      rw [pow_succ', mul_assoc, hs _ hw', Complex.add_im, Complex.mul_im]
      simp only [Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero]
      rw [ih, pow_succ']
      ring
  have hU : U = 1 := by
    let w : ℂ := Complex.I
    have hw : 0 < w.im := by simp [w]
    have hlimR : Filter.Tendsto (fun n : ℕ ↦ b / a ^ n) Filter.atTop (nhds 0) := by
      have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr ha0.le)
        ((inv_lt_one₀ ha0).mpr ha)).const_mul b
      simpa [div_eq_mul_inv, inv_pow] using hh
    have hlimC : Filter.Tendsto (fun n : ℕ ↦ ((b / a ^ n : ℝ) : ℂ)) Filter.atTop (nhds 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hlimR
    have hlim : Filter.Tendsto (fun n : ℕ ↦ w + (b / a ^ n : ℝ)) Filter.atTop (nhds w) := by
      simpa using tendsto_const_nhds.add hlimC
    have heq (n : ℕ) : (f (w + (b / a ^ n : ℝ))).im = U * (f w).im := by
      have hw' : 0 < (w + (b / a ^ n : ℝ)).im := by
        rw [Complex.add_im, Complex.ofReal_im, add_zero]
        exact hw
      have hscl : (a : ℂ)^n * (w + (b / a ^ n : ℝ)) = (a : ℂ)^n * w + b := by
        push_cast
        field_simp
      have hw'' : 0 < (((a : ℂ)^n) * w).im := by
        rw [← Complex.ofReal_pow, Complex.mul_im]
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos (pow_pos ha0 n) hw
      have hh := him n (w + (b / a ^ n : ℝ)) hw'
      rw [hscl, ht _ hw'', Complex.add_im, Complex.mul_im] at hh
      simp only [Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero, him n w hw] at hh
      have hh' : A ^ n * (f (w + (b / a ^ n : ℝ))).im = A ^ n * (U * (f w).im) := by
        rw [← hh]; ring
      exact mul_left_cancel₀ (pow_ne_zero _ (ne_of_gt hA)) hh'
    have hfLim := Complex.continuous_im.continuousAt.tendsto.comp ((hf w hw).continuousAt.tendsto.comp hlim)
    have hl : Filter.Tendsto (fun n : ℕ ↦ (f (w + (b / a ^ n : ℝ))).im) Filter.atTop (nhds (U * (f w).im)) := by
      simp only [heq]
      exact tendsto_const_nhds
    have hu' : (f w).im = U * (f w).im := tendsto_nhds_unique hfLim hl
    have hfpos := hu w hw
    nlinarith
  let D : Set ℂ := {z | 0 < z.im}
  have hDo : IsOpen D := isOpen_lt continuous_const Complex.continuous_im
  have hDc : IsPreconnected D := (convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm |>.isPreconnected
  have hd : DifferentiableOn ℂ f D := fun z hz => (hf z hz).differentiableWithinAt
  have hder : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ (deriv f) z := by
    intro z hz
    exact ((hd.deriv hDo) z hz).differentiableAt (hDo.mem_nhds hz)
  have hdt (z : ℂ) (hz : 0 < z.im) : deriv f (z + b) = deriv f z := by
    have heq : (fun w : ℂ => f (w + b)) =ᶠ[nhds z] (fun w => f w + V) := by
      filter_upwards [hDo.mem_nhds hz] with w hw
      simpa [hU] using ht w hw
    have hh := heq.deriv_eq
    rw [deriv_comp_add_const] at hh
    simpa [deriv_add_const] using hh
  have hds (z : ℂ) (hz : 0 < z.im) :
      (a : ℂ) * deriv f (a * z) = A * deriv f z := by
    have heq : (fun w : ℂ => f (a * w)) =ᶠ[nhds z] (fun w => A * f w + B) := by
      filter_upwards [hDo.mem_nhds hz] with w hw
      exact hs w hw
    have hh := heq.deriv_eq
    rw [deriv_comp_mul_left] at hh
    simp only [smul_eq_mul] at hh
    simpa [deriv_add_const, deriv_const_mul] using hh
  by_cases hAa : A = a
  · let c : ℝ := V / b
    let d : ℝ := B / (1 - a)
    let g : ℂ → ℂ := fun z => f z - c * z - d
    have hd1 : (1 - (a : ℂ)) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_lt ha))
    have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb
    have hc : (c : ℂ) * b = V := by
      simp only [c, Complex.ofReal_div]
      field_simp
    have hdc : (1 - (a : ℂ)) * d = B := by
      simp only [d, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
      field_simp
    have hg : ∀ z : ℂ, 0 < z.im → g z = 0 := by
      apply eq_zero_of_dilation_period (f := g) (c := (a : ℂ)) ?_ ha hb haC ?_ ?_ ?_
      · intro z hz
        have hl : DifferentiableAt ℂ (fun z : ℂ => (c : ℂ) * z) z := by fun_prop
        exact ((hf z hz).sub hl).sub (differentiableAt_const (d : ℂ))
      · exact_mod_cast (ne_of_gt ha)
      · intro z hz
        have hh := hs z hz
        rw [hAa] at hh
        dsimp [g]
        rw [hh]
        linear_combination -hdc
      · intro z hz
        have hh := ht z hz
        rw [hU] at hh
        simp only [Complex.ofReal_one, one_mul] at hh
        dsimp [g]
        rw [hh]
        linear_combination -hc
    have hci : 0 < c := by
      have hh := hu Complex.I (by simp)
      have hgI := hg Complex.I (by simp)
      dsimp [g] at hgI
      have hi : f Complex.I = (c : ℂ) * Complex.I + d := by linear_combination hgI
      rw [hi] at hh
      simpa [Complex.add_im, Complex.mul_im] using hh
    right
    refine ⟨c, d, hci, ?_⟩
    intro z hz
    have hh := hg z hz
    dsimp [g] at hh
    linear_combination hh
  · have hratio : (A : ℂ) / a ≠ 1 := by
      intro hh
      have : (A : ℂ) = a := (div_eq_one_iff_eq haC).mp hh
      exact hAa (Complex.ofReal_injective this)
    have hzero : ∀ z : ℂ, 0 < z.im → deriv f z = 0 := by
      apply eq_zero_of_dilation_period hder ha hb (div_ne_zero hA0 haC) hratio
      · intro z hz
        have hh := hds z hz
        rw [div_mul_eq_mul_div]
        apply (eq_div_iff haC).2
        simpa [mul_comm] using hh
      · exact hdt
    left
    intro z hz
    exact hDo.is_const_of_deriv_eq_zero hDc hd (fun x hx => hzero x hx) hz (by simp [D])

end ComplexGeometry
