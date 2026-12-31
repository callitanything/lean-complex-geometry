module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The integral of a radial cutoff

For a continuously differentiable `χ` with `χ 0 = 1` which vanishes from one
on, the integral of `χ'(|z|²)` over the plane is `-π`.
-/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace ComplexGeometry.RiemannSphere

variable {χ : ℝ → ℝ}

theorem integral_deriv_cutoff (hs : ContDiff ℝ 1 χ) (h₀ : χ 0 = 1)
    (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0) :
    ∫ z : ℂ, deriv χ (‖z‖ ^ 2) = -Real.pi := by
  have hd : ∫ r in Ioi (0 : ℝ), 2 * r * deriv χ (r ^ 2) = -1 := by
    have hderiv (r : ℝ) : deriv (fun r ↦ χ (r ^ 2)) r = 2 * r * deriv χ (r ^ 2) := by
      have h := ((hs.differentiable one_ne_zero).differentiableAt (x := r ^ 2)).hasDerivAt.comp r
        (hasDerivAt_pow 2 r)
      refine h.deriv.trans ?_
      norm_num
      ring
    have hc : HasCompactSupport fun r : ℝ ↦ χ (r ^ 2) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 1) fun r hr ↦ by
        rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,not_le] at hr
        exact h₁ _ (by nlinarith [sq_abs r])
    have h := HasCompactSupport.integral_Ioi_deriv_eq (f := fun r : ℝ ↦ χ (r ^ 2))
      (hs.comp (contDiff_id.pow 2)) hc 0
    simp only [hderiv] at h
    rw [h]
    norm_num
    exact h₀
  have hp := integral_fun_norm_addHaar (E := ℂ) volume (fun r ↦ deriv χ (r ^ 2))
  rw [hp,Complex.finrank_real_complex]
  have hv : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    simp [Measure.real,Complex.volume_ball]
  have hi : ∫ y in Ioi (0 : ℝ), y ^ (2 - 1) • deriv χ (y ^ 2) = -(1 / 2) := by
    have h : ∀ r : ℝ, 2 * r * deriv χ (r ^ 2) = 2 * (r ^ (2 - 1) • deriv χ (r ^ 2)) := by
      intro r
      simp
      ring
    simp only [h] at hd
    rw [integral_const_mul] at hd
    linarith
  rw [hv,hi]
  simp only [nsmul_eq_mul,smul_eq_mul]
  push_cast
  ring

/-- The density has compact support, so its integral is an integral of an
integrable function and not the value zero assigned to other functions. -/
theorem integrable_logarithmic_density (hs : ContDiff ℝ 1 χ) (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0)
    (a : ℂ) :
    Integrable (fun z : ℂ ↦ (-2 * Complex.I * a) * Complex.ofReal (deriv χ (‖z‖ ^ 2))) := by
  have hc : Continuous fun z : ℂ ↦ (-2 * Complex.I * a) * Complex.ofReal (deriv χ (‖z‖ ^ 2)) := by
    have := hs.continuous_deriv le_rfl
    fun_prop
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz ↦ ?_)
  have hz' : 1 < ‖z‖ ^ 2 := by
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hz
    nlinarith
  have he : χ =ᶠ[𝓝 (‖z‖ ^ 2)] fun _ ↦ 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds hz'] with t ht
    exact h₁ t (le_of_lt ht)
  rw [he.deriv_eq]
  simp

/-- The integral of the density of `-a ∂̄ρ ∧ dz/z`, where `ρ = χ(|z|²)`. For
`dx ∧ dy` this density is `-2i a χ'(|z|²)`, so the integral is
`(-2i a)(-π) = 2πi a`. -/
theorem integral_logarithmic_density (hs : ContDiff ℝ 1 χ) (h₀ : χ 0 = 1)
    (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0) (a : ℂ) :
    ∫ z : ℂ, (-2 * Complex.I * a) * Complex.ofReal (deriv χ (‖z‖ ^ 2)) =
      2 * Complex.ofReal Real.pi * Complex.I * a := by
  rw [integral_const_mul,integral_complex_ofReal,integral_deriv_cutoff hs h₀ h₁]
  push_cast
  ring

end ComplexGeometry.RiemannSphere
