module

public import Mathlib.Analysis.Complex.Schwarz

/-!
# The multiplier of a real translation on the upper half-plane
-/

public section

open Metric Set
open scoped ComplexConjugate

namespace ComplexGeometry

private theorem upper_norm_le (u v : ℂ) (hu : 0 < u.im) (hv : 0 < v.im) :
    ‖u - v‖ ≤ ‖u - conj v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  nlinarith

private theorem upper_sub_conj_ne (u v : ℂ) (hu : 0 < u.im) (hv : 0 < v.im) :
    u - conj v ≠ 0 := by
  intro hh
  have he := congrArg Complex.im hh
  simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at he
  linarith

private theorem upper_ball_im (z w : ℂ) (hw : w ∈ ball z z.im) : 0 < w.im := by
  have hd : ‖w - z‖ < z.im := by simpa [mem_ball, dist_eq_norm] using hw
  have hh := Complex.abs_im_le_norm (w - z)
  simp only [Complex.sub_im] at hh
  have := (abs_le.mp hh).1
  linarith

private theorem schwarz_translation_bound {f : ℂ → ℂ}
    (hf : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ f w)
    (hu : ∀ w : ℂ, 0 < w.im → 0 < (f w).im)
    (z : ℂ) (hz : 1 < z.im) :
    ‖(f (z + 1) - f z) / (f (z + 1) - conj (f z))‖ ≤ 1 / z.im := by
  have hzpos : 0 < z.im := by linarith
  let F : ℂ → ℂ := fun w => (f w - f z) / (f w - conj (f z))
  have hF : DifferentiableOn ℂ F (ball z z.im) := by
    intro w hw
    have hwpos := upper_ball_im z w hw
    exact (((hf w hwpos).sub_const _).div ((hf w hwpos).sub_const _)
      (upper_sub_conj_ne _ _ (hu w hwpos) (hu z hzpos))).differentiableWithinAt
  have hFz : F z = 0 := by simp [F]
  have hmaps : MapsTo F (ball z z.im) (closedBall (F z) 1) := by
    intro w hw
    have hwpos := upper_ball_im z w hw
    have hden := upper_sub_conj_ne (f w) (f z) (hu w hwpos) (hu z hzpos)
    rw [hFz, mem_closedBall, dist_zero_right]
    change ‖(f w - f z) / (f w - conj (f z))‖ ≤ 1
    rw [norm_div, div_le_one₀ (norm_pos_iff.mpr hden)]
    exact upper_norm_le _ _ (hu w hwpos) (hu z hzpos)
  have hw : z + 1 ∈ ball z z.im := by
    simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_one]
    exact hz
  have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball hF hmaps hw
  simpa [F, hFz, dist_eq_norm, div_one] using hh

theorem multiplier_eq_one_of_translation {f : ℂ → ℂ}
    (hf : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ f w)
    (hu : ∀ w : ℂ, 0 < w.im → 0 < (f w).im) {a b : ℝ} (ha : 0 < a)
    (ht : ∀ w : ℂ, 0 < w.im → f (w + 1) = a * f w + b) : a = 1 := by
  by_contra hne
  have hnum : 0 < |a - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hap : 0 < a + 1 := by linarith
  let y : ℝ := 2 + (a + 1) / |a - 1|
  have hy : 1 < y := by
    have hh : 0 < (a + 1) / |a - 1| := div_pos hap hnum
    dsimp [y]
    linarith
  let z : ℂ := y * Complex.I
  have hzi : z.im = y := by simp [z]
  have hz : 1 < z.im := hzi ▸ hy
  have hpos : 0 < z.im := by linarith
  have hsz := schwarz_translation_bound hf hu z hz
  have htz := ht z hpos
  have hden : f (z + 1) - conj (f z) ≠ 0 := by
    apply upper_sub_conj_ne
    · apply hu
      simp only [Complex.add_im, Complex.one_im, add_zero]
      exact hpos
    · exact hu z hpos
  have hdenpos : 0 < ‖f (z + 1) - conj (f z)‖ := norm_pos_iff.mpr hden
  have hsq : |a - 1| ^ 2 * ‖f (z + 1) - conj (f z)‖ ^ 2 ≤
      (a + 1) ^ 2 * ‖f (z + 1) - f z‖ ^ 2 := by
    rw [htz]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, sq_abs]
    have hsq' : 0 ≤ (4 * a) * ((a - 1) * (f z).re + b) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    nlinarith
  have hlower : |a - 1| ≤ (a + 1) * ‖(f (z + 1) - f z) / (f (z + 1) - conj (f z))‖ := by
    rw [norm_div]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hdenpos).mpr
    have hnonneg : 0 ≤ (a + 1) * ‖f (z + 1) - f z‖ := mul_nonneg hap.le (norm_nonneg _)
    apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) hdenpos.le) hnonneg).mp
    nlinarith [hsq]
  have hbound : |a - 1| ≤ (a + 1) * (1 / y) := by
    apply hlower.trans
    apply mul_le_mul_of_nonneg_left _ hap.le
    simpa [hzi] using hsz
  have hypos : 0 < y := by linarith
  have hdiv := (le_div_iff₀ hypos).mp (by simpa [div_eq_mul_inv] using hbound)
  have hmult : |a - 1| * y = 2 * |a - 1| + (a + 1) := by
    dsimp [y]
    field_simp
  linarith

end ComplexGeometry
