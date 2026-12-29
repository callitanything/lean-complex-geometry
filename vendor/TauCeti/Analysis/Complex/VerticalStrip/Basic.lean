/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/VerticalStrip/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.RCLike.TangentCone
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Vertical strips

Mathlib's three-lines theorem is stated on the open strip `verticalStrip a b` and the closed
strip `verticalClosedStrip a b`, the preimages of `Ioo a b` and `Icc a b` under `Complex.re`.
This file records their membership criteria, behavior under reflection (including preservation of
`DiffContOnCl` under the conjugated reflection `z ↦ a + b - conj z`,
`DiffContOnCl.conj_comp_sub_conj_verticalStrip`), convexity, closure,
their images in annuli under the translated exponential `w ↦ z₀ + exp w`, unique
differentiability (`uniqueDiffOn_verticalClosedStrip`), vanishing of imaginary parts of iterated
derivatives along the real segment for functions real-valued on `[a, b]`
(`ContDiffOn.im_iteratedDerivWithin_verticalClosedStrip_eq_zero`), the vertical Taylor–Lagrange
expansion of `Im f(c + i y)` (`TauCeti.exists_im_add_mul_I_eq_taylor_odd`), the bound
`‖exp ((z - θ) a)‖ ≤ exp |a|` on the closed unit strip for `0 ≤ θ ≤ 1` (`norm_exp_sub_mul_le`)
and its complex-power form `‖b ^ ((z - θ) s)‖ ≤ exp |s log b|` for `0 < b`
(`norm_ofReal_cpow_sub_mul_le`), the exponential gauge multiplier `scaleFactor` normalizing strip
boundary bounds, holomorphic primitives `Complex.wedgeIntegral` for functions satisfying
`DiffContOnCl` on a vertical strip (specializing `TauCeti.Analysis.Complex.HasPrimitives.Basic` to
`verticalClosedStrip a b = Icc a b ×ℂ univ`), and the Cauchy rectangle contour-shift identity
`DiffContOnCl.intervalIntegral_add_mul_I_eq` equating vertical line integrals of vertically
periodic holomorphic strip functions.
-/

public section

open Complex Complex.HadamardThreeLines Set
open scoped Interval Topology

namespace TauCeti.Complex.HadamardThreeLines

variable {a b : ℝ} {z : ℂ}

@[simp] theorem mem_verticalStrip_iff : z ∈ verticalStrip a b ↔ z.re ∈ Ioo a b := Iff.rfl

@[simp] theorem mem_verticalClosedStrip_iff : z ∈ verticalClosedStrip a b ↔ z.re ∈ Icc a b :=
  Iff.rfl

theorem isOpen_verticalStrip (a b : ℝ) : IsOpen (verticalStrip a b) :=
  isOpen_Ioo.preimage continuous_re

theorem verticalStrip_subset_verticalClosedStrip (a b : ℝ) :
    verticalStrip a b ⊆ verticalClosedStrip a b :=
  preimage_mono Ioo_subset_Icc_self

theorem closure_verticalStrip_subset (a b : ℝ) :
    closure (verticalStrip a b) ⊆ verticalClosedStrip a b := by
  rw [verticalStrip, closure_preimage_re]
  exact preimage_mono (closure_minimal Ioo_subset_Icc_self isClosed_Icc)

/-- When `a < b`, the closure of the open vertical strip `verticalStrip a b` is the closed strip
`verticalClosedStrip a b`. -/
theorem closure_verticalStrip (hab : a < b) :
    closure (verticalStrip a b) = verticalClosedStrip a b := by
  rw [verticalStrip, closure_preimage_re, closure_Ioo hab.ne, verticalClosedStrip]

end TauCeti.Complex.HadamardThreeLines

namespace TauCeti.Complex.HadamardThreeLines

variable {a b : ℝ} {z : ℂ}

/-- For `0 ≤ θ ≤ 1` and `z` in the closed unit strip, `|re z - θ| ≤ 1`, so the exponential
`exp ((z - θ) a)` with real slope `a` has modulus at most `exp |a|`. -/
theorem norm_exp_sub_mul_le {θ : ℝ} (hθ : θ ∈ Icc 0 1) (a : ℝ)
    (hz : z ∈ verticalClosedStrip 0 1) : ‖exp ((z - θ) * a)‖ ≤ Real.exp |a| := by
  rw [norm_exp]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  simp only [mul_re, sub_re, ofReal_re, sub_im, ofReal_im, mul_zero, sub_zero, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (abs_le.2 ⟨by linarith [hz.1, hθ.2], by linarith [hz.2, hθ.1]⟩)

section ScaleFactor

/-- The exponential gauge multiplier `exp ((z - 1) * log M₀ - z * log M₁)` on the unit vertical
strip, equal to `M₀ ^ (z - 1) * M₁ ^ (-z)` for `0 < M₀` and `0 < M₁`, with modulus `M₀⁻¹` on
`re z = 0` and `M₁⁻¹` on `re z = 1`. -/
noncomputable def scaleFactor (M₀ M₁ : ℝ) (z : ℂ) : ℂ :=
  exp ((z - 1) * Real.log M₀ - z * Real.log M₁)

variable {M₀ M₁ : ℝ}

theorem differentiable_scaleFactor (M₀ M₁ : ℝ) : Differentiable ℂ (scaleFactor M₀ M₁) := by
  unfold scaleFactor; fun_prop

theorem norm_scaleFactor (z : ℂ) :
    ‖scaleFactor M₀ M₁ z‖ = Real.exp ((z.re - 1) * Real.log M₀ - z.re * Real.log M₁) := by
  simp [scaleFactor, norm_exp]

theorem norm_scaleFactor_le {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    ‖scaleFactor M₀ M₁ z‖ ≤ Real.exp (|Real.log M₀| + |Real.log M₁|) := by
  rw [norm_scaleFactor]; refine Real.exp_le_exp.2 ?_
  nlinarith [hz.1, hz.2, neg_abs_le (Real.log M₀), le_abs_self (Real.log M₀),
    neg_abs_le (Real.log M₁), le_abs_self (Real.log M₁), abs_nonneg (Real.log M₀)]

theorem norm_scaleFactor_mul_I (hM₀ : 0 < M₀) (t : ℝ) : ‖scaleFactor M₀ M₁ (t * I)‖ = M₀⁻¹ := by
  simp [norm_scaleFactor, Real.exp_neg, Real.exp_log hM₀]

theorem norm_scaleFactor_one_add_mul_I (hM₁ : 0 < M₁) (t : ℝ) :
    ‖scaleFactor M₀ M₁ (1 + t * I)‖ = M₁⁻¹ := by
  simp [norm_scaleFactor, Real.exp_neg, Real.exp_log hM₁]

theorem norm_scaleFactor_mul_rpow (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (θ : ℝ) :
    ‖scaleFactor M₀ M₁ θ‖ * (M₀ ^ (1 - θ) * M₁ ^ θ) = 1 := by
  rw [norm_scaleFactor, Real.rpow_def_of_pos hM₀, Real.rpow_def_of_pos hM₁, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_zero]
  congr 1; simp only [ofReal_re]; ring

end ScaleFactor

end TauCeti.Complex.HadamardThreeLines

section Reflection

open TauCeti.Complex.HadamardThreeLines
open scoped ComplexConjugate

variable {a b : ℝ}

end Reflection

section Primitive

open TauCeti.Complex.HadamardThreeLines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {a b : ℝ}

end Primitive

section ContourShift

open TauCeti.Complex.HadamardThreeLines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {a b : ℝ}

/-- **Contour shift across a vertical strip.** If `f : ℂ → E` is holomorphic on `verticalStrip a b`
(`a ≤ b`), continuous on its closure, and vertically periodic of period `T` on `[a, b]`, then its
vertical interval integrals along `re z = a` and `re z = b` over `0..T` agree. -/
theorem DiffContOnCl.intervalIntegral_add_mul_I_eq (hf : DiffContOnCl ℂ f (verticalStrip a b))
    (hab : a ≤ b) (T : ℝ) (hper : ∀ x ∈ Icc a b, f (x + T * I) = f x) :
    (∫ y : ℝ in 0..T, f (a + y * I)) = ∫ y : ℝ in 0..T, f (b + y * I) := by
  rcases hab.eq_or_lt with rfl | hab; · rfl
  have hrect := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
    ⟨a, 0⟩ ⟨b, T⟩
    (hf.continuousOn.mono fun _ hz => by
      rw [closure_verticalStrip hab]; simpa [uIcc_of_le hab.le] using hz.1)
    (hf.differentiableOn.mono fun _ hz => by
      simpa [min_eq_left hab.le, max_eq_right hab.le] using hz.1)
  have htop : (∫ x : ℝ in a..b, f (x + T * I)) = ∫ x : ℝ in a..b, f (x + (0 : ℝ) * I) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [ofReal_zero, zero_mul, add_zero]; exact hper x (uIcc_of_le hab.le ▸ hx)
  rw [htop, sub_self, zero_add, sub_eq_zero, smul_right_inj I_ne_zero] at hrect; exact hrect.symm

/-- Twisting a `T`-vertically periodic strip function by `exp (-(2π m / T) z)` (`m : ℤ`) preserves
vertical `T`-periodicity, so its vertical integrals over `0..T` along `re z = a` and `re z = b`
agree. -/
theorem DiffContOnCl.intervalIntegral_exp_smul_add_mul_I_eq
    (hf : DiffContOnCl ℂ f (verticalStrip a b)) (hab : a ≤ b) (T : ℝ)
    (hper : ∀ x ∈ Icc a b, f (x + T * I) = f x) (m : ℤ) :
    (∫ y : ℝ in 0..T, exp (-(2 * Real.pi * m / T : ℂ) * (a + y * I)) • f (a + y * I)) =
      ∫ y : ℝ in 0..T, exp (-(2 * Real.pi * m / T : ℂ) * (b + y * I)) • f (b + y * I) := by
  rcases eq_or_ne T 0 with rfl | hT; · simp
  set ω : ℂ := -(2 * Real.pi * m / T : ℂ)
  refine ((by fun_prop : Differentiable ℂ fun z : ℂ => exp (ω * z)).diffContOnCl.smul
    hf).intervalIntegral_add_mul_I_eq hab T fun x hx => ?_
  have hωT : ω * (T * I) = ((-m : ℤ) : ℂ) * (2 * Real.pi * I) := by
    have : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT; simp only [ω]; push_cast; field_simp
  simp only [hper x hx, mul_add, Complex.exp_add, hωT, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end ContourShift

section VerticalTaylor

open scoped Nat

namespace TauCeti

end TauCeti

end VerticalTaylor
