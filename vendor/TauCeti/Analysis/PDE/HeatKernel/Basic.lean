/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/PDE/HeatKernel/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Fourier.Convolution

/-!
# The heat kernel on a Euclidean space

On a finite-dimensional real inner product space `E` of dimension `n`, the **heat kernel**
(Gauss–Weierstrass kernel) at time `t > 0` is the Gaussian

`K_t(x) = (4πt)^(-n/2) exp(-‖x‖² / (4t))`.

It is the fundamental solution of the heat equation `∂ₜu = Δu` on `ℝⁿ`: the solution of the Cauchy
problem with initial datum `g` is `u(t, ·) = K_t ⋆ g`, and the heat semigroup is convolution with
`K_t`. This file records the basic properties of the kernel itself on which that theory rests:

* `K_t` is smooth in `x`, positive, and has total mass one;
* `K` solves the heat equation: `∂ₜ K_t(x) = Δ K_t(x)` for `t > 0`;
* the semigroup (Chapman–Kolmogorov) identity `K_t ⋆ K_s = K_{t+s}`;
* its Fourier transform, in Mathlib's convention `𝓕 f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`, is
  `𝓕 K_t(ξ) = exp(-4π² t ‖ξ‖²)`.

The value of `heatKernel t x` for `t ≤ 0` carries no meaning: it is whatever Mathlib's conventions
for real powers and division by zero give. Statements that use the kernel as a heat kernel
(positivity, mass one, the heat equation, the semigroup and Fourier identities) assume `0 < t`.
Identities that follow formally from the defining formula, such as the parabolic scaling (stated
for `0 ≤ t`) or the formula for the Laplacian (stated for every `t`), carry no such hypothesis and
hold in the degenerate cases only through those conventions.

## Main declarations

* `TauCeti.heatKernel`: the heat kernel `K_t(x)`.
* `TauCeti.heatKernel_pos`: `K_t > 0` for `t > 0`.
* `TauCeti.heatKernel_le`: the pointwise bound by `(4πt)^(-n/2)`.
* `TauCeti.heatKernel_mul_eq_mul_heatKernel_smul`: the parabolic scaling between two times,
  `K_{ts}(x) = (√t)⁻¹ ^ n K_s((√t)⁻¹ • x)` for `t ≥ 0`.
* `TauCeti.heatKernel_eq_mul_heatKernel_one_smul`: its case `s = 1`,
  `K_t(x) = (√t)⁻¹ ^ n K_1((√t)⁻¹ • x)` for `t ≥ 0`.
* `TauCeti.contDiff_heatKernel`: `K_t` is smooth.
* `TauCeti.contDiffAt_heatKernel_uncurry`, `TauCeti.differentiableAt_heatKernel_uncurry`: joint
  smoothness and differentiability in time and space for `t > 0`.
* `TauCeti.hasGradientAt_heatKernel`: the gradient of `K_t` at `x` is `-(2t)⁻¹ K_t(x) x`.
* `TauCeti.norm_fderiv_heatKernel`: its size, `‖∇K_t(x)‖ = ‖x‖ / (2t) K_t(x)` for `t ≥ 0`.
* `TauCeti.integral_heatKernel`: `∫ K_t = 1` for `t > 0`.
* `TauCeti.eLpNorm_heatKernel_le`: an explicit `Lᵠ` bound for `1 ≤ q ≤ ∞`.
* `TauCeti.memLp_heatKernel`: for `t > 0`, `K_t` belongs to every `Lᵠ`, `0 < q ≤ ∞`.
* `TauCeti.laplacian_heatKernel`: `Δ K_t(x) = (‖x‖² / (4t²) - n / (2t)) K_t(x)`.
* `TauCeti.fderiv_heatKernel_apply_self`: the radial derivative in terms of the kernel and its
  Laplacian, `D K_t(x) x = -n K_t(x) - 2t Δ K_t(x)`.
* `TauCeti.hasDerivAt_heatKernel`: the heat equation `∂ₜ K_t(x) = Δ K_t(x)` for `t > 0`.
* `TauCeti.heatKernel_convolution_heatKernel`: the semigroup identity `K_t ⋆ K_s = K_{t+s}`.
* `TauCeti.fourier_heatKernel`: `𝓕 K_t(ξ) = exp(-4π² t ‖ξ‖²)`.
* `TauCeti.heatKernel_convolution_cexp_inner`, `TauCeti.heatKernel_convolution_sin_inner`,
  `TauCeti.heatKernel_convolution_cos_inner`: the plane waves are eigenfunctions of the heat flow,
  `K_t ⋆ exp (i ⟪ξ, ·⟫) = exp (-t ‖ξ‖²) exp (i ⟪ξ, ·⟫)`, and likewise for `sin ⟪ξ, ·⟫` and
  `cos ⟪ξ, ·⟫`.
* `TauCeti.fourierInv_exp_neg_mul_norm_sq`: the inverse Fourier transform of `exp(-4π² t ‖ξ‖²)`
  is `K_t`.
* `TauCeti.fourier_heatKernel_convolution`: `𝓕 (K_t ⋆ f)(ξ) = exp(-4π² t ‖ξ‖²) • 𝓕 f(ξ)` for
  integrable `f`.
* `TauCeti.heatKernel_convolution_eq_intervalIntegral`: on `ℝ`, the heat kernel smoothing of a
  function supported in `[a, b]` is an integral over `[a, b]` against a Gaussian.

## References

* L. C. Evans, *Partial Differential Equations*, Section 2.3.1.
* E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter I,
  Theorem 1.13.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Real
open scoped RealInnerProductSpace Convolution FourierTransform ContDiff ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **heat kernel** (Gauss–Weierstrass kernel) on a finite-dimensional real inner product
space `E` of dimension `n`: `K_t(x) = (4πt)^(-n/2) exp(-‖x‖² / (4t))`. It is meaningful only for
`t > 0`. -/
def heatKernel (t : ℝ) (x : E) : ℝ :=
  (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / (4 * t))

/-- The defining formula of the heat kernel. -/
theorem heatKernel_apply (t : ℝ) (x : E) :
    heatKernel t x = (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / (4 * t)) :=
  (rfl)

/-- The heat kernel is positive at every positive time. -/
theorem heatKernel_pos {t : ℝ} (ht : 0 < t) (x : E) : 0 < heatKernel t x := by
  rw [heatKernel_apply]
  positivity

section Laplacian

variable [FiniteDimensional ℝ E]

end Laplacian

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The heat kernel has mass one. -/
@[simp]
theorem integral_heatKernel {t : ℝ} (ht : 0 < t) : ∫ x : E, heatKernel t x = 1 := by
  have h4t : 0 < 4 * t := by positivity
  have hexp : ∀ x : E, -‖x‖ ^ 2 / (4 * t) = -(4 * t)⁻¹ * ‖x‖ ^ 2 := fun x => by ring
  simp_rw [heatKernel_apply, hexp, integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (inv_pos.2 h4t), div_inv_eq_mul, neg_div,
    rpow_neg (by positivity : 0 ≤ 4 * π * t)]
  rw [show π * (4 * t) = 4 * π * t by ring, inv_mul_cancel₀ (by positivity)]

/-- The heat kernel is integrable at every positive time. -/
theorem integrable_heatKernel {t : ℝ} (ht : 0 < t) : Integrable (heatKernel t : E → ℝ) :=
  Integrable.of_integral_ne_zero (by simp [integral_heatKernel ht])

/-- **The Fourier transform of the heat kernel.** In Mathlib's normalization
`𝓕 f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`, `𝓕 K_t(ξ) = exp(-4π² t ‖ξ‖²)` for `t > 0`. -/
theorem fourier_heatKernel {t : ℝ} (ht : 0 < t) (ξ : E) :
    𝓕 (fun x : E => (heatKernel t x : ℂ)) ξ = (exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) := by
  set c : ℝ := (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hb : 0 < ((4 * t : ℝ)⁻¹ : ℂ).re := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
    positivity
  have hK : (fun x : E => (heatKernel t x : ℂ)) =
      (c : ℂ) • fun x => Complex.exp (-((4 * t : ℝ)⁻¹ : ℂ) * ‖x‖ ^ 2) := funext fun x => by
    rw [Pi.smul_apply, smul_eq_mul, heatKernel_apply, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  -- The Fourier transform is homogeneous, and Mathlib computes it on a centred Gaussian.
  rw [hK, fourier_eq]
  simp_rw [Pi.smul_apply, smul_comm _ (c : ℂ), integral_smul, ← fourier_eq,
    fourier_gaussian_innerProductSpace hb, smul_eq_mul]
  -- Collect the normalizing constants: `(4πt)^(-n/2) (π / (4t)⁻¹)^(n/2) = 1`.
  have hpow : ((π : ℂ) / ((4 * t : ℝ) : ℂ)⁻¹) ^ ((Module.finrank ℝ E : ℂ) / 2) =
      ((4 * π * t) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) := by
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 1
    field_simp
  have hexp : Complex.exp (-(π : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / ((4 * t : ℝ) : ℂ)⁻¹) =
      (exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) := by
    rw [Complex.ofReal_exp]
    push_cast
    congr 1
    field_simp
  have hc : c * (4 * π * t) ^ ((Module.finrank ℝ E : ℝ) / 2) = 1 := by
    simp only [c, neg_div]
    rw [rpow_neg (by positivity), inv_mul_cancel₀ (by positivity)]
  rw [hpow, hexp, ← mul_assoc, ← Complex.ofReal_mul, hc, Complex.ofReal_one, one_mul]

end TauCeti
