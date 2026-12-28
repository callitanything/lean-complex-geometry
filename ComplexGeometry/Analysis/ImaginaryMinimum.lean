module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Reducing an extremum of the imaginary part to a modulus bound
-/

public section

open Filter Function Set Metric
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Z : Set E} {x : E}

/-- The implication on the subset suffices, with no conditions on the
modulus outside the subset. -/
theorem eventually_eq_of_im_min_of_norm
    (h : ∀ g : E → ℂ, AnalyticAt ℂ g x → g x = 1 →
      (∀ᶠ y in 𝓝 x, y ∈ Z → ‖g y‖ ≤ 1) → ∀ᶠ y in 𝓝 x, y ∈ Z → g y = 1)
    {f : E → ℂ} (hf : AnalyticAt ℂ f x)
    (hm : ∀ᶠ y in 𝓝 x, y ∈ Z → (f x).im ≤ (f y).im) :
    ∀ᶠ y in 𝓝 x, y ∈ Z → f y = f x := by
  let g : E → ℂ := fun y ↦ (1 - Complex.I * (f y - f x))⁻¹
  have hg : AnalyticAt ℂ g x := by
    apply AnalyticAt.inv
    · exact analyticAt_const.sub (analyticAt_const.mul (hf.sub analyticAt_const))
    · simp
  have hgx : g x = 1 := by simp [g]
  have hbound : ∀ᶠ y in 𝓝 x, y ∈ Z → ‖g y‖ ≤ 1 := by
    filter_upwards [hm] with y hy hyZ
    have hre : (1 : ℝ) ≤ (1 - Complex.I * (f y - f x)).re := by
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.sub_im, zero_mul, one_mul, zero_sub]
      linarith [hy hyZ]
    have hnorm : (1 : ℝ) ≤ ‖1 - Complex.I * (f y - f x)‖ :=
      hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    change ‖(1 - Complex.I * (f y - f x))⁻¹‖ ≤ 1
    rw [norm_inv]
    exact (inv_le_one₀ (by linarith)).2 hnorm
  filter_upwards [h g hg hgx hbound] with y hy hyZ
  have he : (1 - Complex.I * (f y - f x))⁻¹ = 1 := hy hyZ
  have he' := congrArg Inv.inv he
  simp only [inv_inv, inv_one] at he'
  have : Complex.I * (f y - f x) = 0 := by linear_combination -he'
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left Complex.I_ne_zero)

theorem eventually_eq_of_im_min {f : E → ℂ} (hf : AnalyticAt ℂ f x)
    (hm : ∀ᶠ y in 𝓝 x, (f x).im ≤ (f y).im) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  have hmax (g : E → ℂ) (hg : AnalyticAt ℂ g x) (hgx : g x = 1)
      (hbound : ∀ᶠ y in 𝓝 x, y ∈ (Set.univ : Set E) → ‖g y‖ ≤ 1) :
      ∀ᶠ y in 𝓝 x, y ∈ (Set.univ : Set E) → g y = 1 := by
    have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y :=
      hg.eventually_analyticAt.mono (fun _ hy ↦ hy.differentiableAt)
    have hl : IsLocalMax (norm ∘ g) x := by
      filter_upwards [hbound] with y hy
      simpa [hgx] using hy (Set.mem_univ y)
    filter_upwards [Complex.eventually_eq_of_isLocalMax_norm hd hl] with y hy _
    simpa [hgx] using hy
  have hm' : ∀ᶠ y in 𝓝 x, y ∈ (Set.univ : Set E) → (f x).im ≤ (f y).im :=
    hm.mono (fun _ hy _ ↦ hy)
  filter_upwards [eventually_eq_of_im_min_of_norm hmax hf hm'] with y hy
  exact hy (Set.mem_univ y)

end ComplexGeometry
