/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Fourier/ChangeOfVariables.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Continuous
public import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Linear change of variables for the Fourier transform

Precomposing a function by a continuous real linear automorphism rescales its Fourier transform
by the inverse absolute determinant and precomposes it by the adjoint of the inverse. This is the
change of coordinates needed to transport Fourier identities from the standard integer lattice
to an arbitrary full lattice. For a dilation `x ↦ c • x` it reads
`𝓕 (f (c • ·)) y = |c ^ n|⁻¹ • 𝓕 f (c⁻¹ • y)` in dimension `n`, for every real `c`. Hence, for
`c ≠ 0`, dilating a function by `c` does not change the `L¹` norm of its inverse Fourier transform
and multiplies the moment `∫ ‖y‖ ^ s ‖𝓕⁻ f y‖` of order `s` of that inverse Fourier transform by
`|c| ^ s`, while for `R > 0` replacing `g` by `g (R⁻¹ • ·)` multiplies the `Lʳ` norms of its
Fourier transform and of its inverse Fourier transform by `R ^ (n - n / r)`.

The Jacobian factor comes from the linear change of variables
`MeasureTheory.Measure.integral_comp_linearMap`. The formulas use the total Bochner
integral, so no integrability hypothesis is necessary. They apply to functions with values in any
complex normed space, including Schwartz functions by coercion.

For Mathlib's transform `VectorFourier.fourierIntegral e μ L` with an arbitrary character `e` and
pairing `L`, rescaling the measure by `c` rescales the transform by `c`, and so the double
transform by `c ^ 2`. Over `ℝ`, replacing the pairing by `(x, y) ↦ L (A x) y` for a linear
automorphism `A` multiplies the transform by `|det A|⁻¹`.

## Main results

* `ContinuousLinearEquiv.fourier_comp`: change of variables for the Fourier transform.
* `ContinuousLinearEquiv.fourierInv_comp`: the corresponding inverse-transform formula.
* `ContinuousLinearEquiv.eLpNorm_fourierInv_comp`: composing frequency data with `A`
  multiplies the inverse Fourier `Lᵖ` seminorm by `|det A| ^ (1 / p - 1)`.
* `TauCeti.fourier_comp_smul`, `TauCeti.fourierInv_comp_smul`: the dilation formulas.
* `TauCeti.fourier_inv_pow_finrank_smul_comp_inv_smul`,
  `TauCeti.fourierInv_inv_pow_finrank_smul_comp_inv_smul`: for `c > 0`, the `L¹`-normalized
  dilation `c⁻ⁿ f (c⁻¹ • ·)` has (inverse) Fourier transform `𝓕 f (c • ·)` (`𝓕⁻ f (c • ·)`).
* `TauCeti.support_fourier_comp_smul`: for `c ≠ 0`, dilating a function by `c` dilates the
  support of its Fourier transform by `c`.
* `TauCeti.integral_norm_rpow_mul_norm_fourierInv_comp_smul`,
  `TauCeti.integral_norm_pow_mul_norm_fourierInv_comp_smul`: for `c ≠ 0`, dilation by `c`
  multiplies the moment of order `s` of the inverse Fourier transform by `|c| ^ s`, for real `s`
  and for natural `s = k`.
* `TauCeti.integral_norm_fourierInv_comp_smul`: dilation by `c ≠ 0` preserves the `L¹` norm of the
  inverse Fourier transform.
* `TauCeti.eLpNorm_fourier_comp_inv_smul`, `TauCeti.eLpNorm_fourierInv_comp_inv_smul`: for
  `R > 0`, replacing `g` by `g (R⁻¹ • ·)` multiplies the `Lʳ` norms of the Fourier transform and
  of the inverse Fourier transform by `R ^ (n - n / r)`.
* `TauCeti.fourier_comp_sub_const`, `TauCeti.fourierInv_comp_sub_const`,
  `TauCeti.support_fourier_comp_sub_const`: translating a function by `a` multiplies its Fourier
  transform by the character `𝐞 (-⟪a, ·⟫)`, and its inverse Fourier transform by `𝐞 ⟪a, ·⟫`, so
  the support of the Fourier transform does not change.
* `TauCeti.integral_norm_fourierInv_comp_sub_const`: translation preserves the `L¹` norm of the
  inverse Fourier transform.
* `TauCeti.fourier_fourierChar_smul`: modulation by the character `𝐞 ⟪·, c⟫` translates the
  Fourier transform by `c`.
* `TauCeti.fourierInv_fourierChar_smul`: modulation by `𝐞 ⟪·, c⟫` translates the inverse
  Fourier transform by `-c`.
* `TauCeti.fourier_smul_const`: the Fourier transform of `f · • v` is `𝓕 f · • v`, and
  `TauCeti.fourier_sum_smul_const` its form for finite sums of integrable functions.
* `Real.conj_fourier_apply`: conjugating the Fourier transform of a scalar function reflects
  and conjugates its input. `Real.star_fourierInv_apply` gives the inverse-transform identity
  for values in any complex normed space with a continuous conjugate-linear involution.
* `Real.fourier_star_apply`: the Fourier transform of `star v` at `x` is the conjugate of that of
  `v` at `-x`.
* `TauCeti.exp_inner_mul_I_eq_fourierChar`: the exponential `exp(i ⟪y, ξ⟫)` is the Fourier
  character at the frequency `ξ / 2π`.
* `VectorFourier.fourierIntegral_smul_measure`,
  `VectorFourier.fourierIntegral_fourierIntegral_smul_measure`: rescaling the measures by `c`
  multiplies the transform by `c` and the double transform by `c ^ 2`.
* `VectorFourier.fourierIntegral_comp_of_map_eq_smul`: change of variables under a measurable
  embedding that scales the measure, at frequencies related by the pairing.
* `VectorFourier.fourierIntegral_comp_linearEquiv`: the transform for the pairing
  `(x, y) ↦ L (A x) y` is `|det A|⁻¹` times the transform of `f ∘ A⁻¹` for `L`.
* `VectorFourier.fourierIntegral_eq_fourierIntegral_flip`: if `L (τ x) y = L y x`, the transform
  for `L` at `z` is the transform for `L.flip` at `τ z`.
-/

public section

open MeasureTheory Module
open scoped ENNReal FourierTransform RealInnerProductSpace Real Pointwise

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Fourier change of variables under a real linear automorphism. The frequency transforms by
the adjoint of the inverse, and the scalar is the inverse absolute determinant. -/
theorem _root_.ContinuousLinearEquiv.fourier_comp (A : E ≃L[ℝ] E) (f : E → F) (y : E) :
    𝓕 (f ∘ A) y = |A.toLinearEquiv.toLinearMap.det|⁻¹ •
      𝓕 f (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y) := by
  have hinner (x : E) :
      ⟪A x, ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y⟫ = ⟪x, y⟫ := by
    simp [ContinuousLinearMap.adjoint_inner_right]
  simp only [Real.fourier_eq, Function.comp_apply]
  simp_rw [← hinner]
  have h := Measure.integral_comp_linearMap volume
    (fun x ↦ 𝐞 (-⟪x, ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y⟫) • f x)
    A.toLinearEquiv.toLinearMap
  simpa only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv] using h

/-- **Fourier transform of a dilation**: `𝓕 (f (c • ·)) y = |c ^ n|⁻¹ • 𝓕 f (c⁻¹ • y)`, where
`n` is the dimension. For `c = 0` both sides vanish, or agree trivially in dimension zero. -/
theorem fourier_comp_smul (f : E → F) (c : ℝ) (y : E) :
    𝓕 (fun x ↦ f (c • x)) y = |c ^ finrank ℝ E|⁻¹ • 𝓕 f (c⁻¹ • y) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rcases subsingleton_or_nontrivial E with hE | hE
    · simp [Real.fourier_eq, Subsingleton.eq_zero, finrank_zero_of_subsingleton]
    · have hn : finrank ℝ E ≠ 0 := (finrank_pos (R := ℝ) (M := E)).ne'
      simp only [Real.fourier_eq, zero_pow hn, abs_zero, inv_zero, zero_smul]
      rcases eq_or_ne (f 0) 0 with h0 | h0
      · simp [h0]
      refine integral_undef fun hi ↦ ?_
      -- The norm of the integrand is the nonzero constant `‖f 0‖`, which is not integrable for
      -- the infinite measure `volume`.
      have : IsFiniteMeasure (volume : Measure E) :=
        (integrable_const_iff_isFiniteMeasure (norm_ne_zero_iff.2 h0)).1 (by simpa using hi.norm)
      exact measure_ne_top (volume : Measure E) Set.univ (measure_univ_of_isAddLeftInvariant _)
  · have hinner (x : E) : ⟪x, y⟫ = ⟪c • x, c⁻¹ • y⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    simp only [Real.fourier_eq]
    simp_rw [hinner]
    rw [Measure.integral_comp_smul volume (fun x ↦ 𝐞 (-⟪x, c⁻¹ • y⟫) • f x), abs_inv]

/-- **Inverse Fourier transform of a dilation**:
`𝓕⁻ (f (c • ·)) y = |c ^ n|⁻¹ • 𝓕⁻ f (c⁻¹ • y)`, where `n` is the dimension. -/
theorem fourierInv_comp_smul (f : E → F) (c : ℝ) (y : E) :
    𝓕⁻ (fun x ↦ f (c • x)) y = |c ^ finrank ℝ E|⁻¹ • 𝓕⁻ f (c⁻¹ • y) := by
  simp only [Real.fourierInv_eq_fourier_neg, fourier_comp_smul f, smul_neg]

/-- Dilating a function by `c ≠ 0` multiplies the moment of order `s` of its inverse Fourier
transform by `|c| ^ s`: `∫ ‖y‖ ^ s ‖𝓕⁻ (f (c • ·)) y‖ = |c| ^ s ∫ ‖y‖ ^ s ‖𝓕⁻ f y‖`, for every
real `s`. -/
theorem integral_norm_rpow_mul_norm_fourierInv_comp_smul (f : E → F) (s : ℝ) {c : ℝ}
    (hc : c ≠ 0) :
    ∫ y, ‖y‖ ^ s * ‖𝓕⁻ (fun x ↦ f (c • x)) y‖ = |c| ^ s * ∫ y, ‖y‖ ^ s * ‖𝓕⁻ f y‖ := by
  have hc' : |c ^ finrank ℝ E| ≠ 0 := abs_ne_zero.2 (pow_ne_zero _ hc)
  have hcs : |c| ^ s ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.2 hc) s).ne'
  have h (y : E) : ‖y‖ ^ s * ‖𝓕⁻ (fun x ↦ f (c • x)) y‖ =
      (|c ^ finrank ℝ E|⁻¹ * |c| ^ s) * (‖c⁻¹ • y‖ ^ s * ‖𝓕⁻ f (c⁻¹ • y)‖) := by
    simp (disch := positivity) only [fourierInv_comp_smul f, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_abs, Real.mul_rpow, Real.inv_rpow]
    field_simp
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_inv_smul volume (fun y ↦ ‖y‖ ^ s * ‖𝓕⁻ f y‖),
    smul_eq_mul]
  field_simp

/-! ### Translation -/

/-! ### Translation in frequency -/

/-! ### Complex conjugation -/

end TauCeti

/-! ### Rescaling the measure and changing the pairing -/

namespace VectorFourier

open scoped NNReal

section General

variable {𝕜 : Type*} [CommRing 𝕜] {V W U : Type*} [AddCommGroup V] [Module 𝕜 V]
  [MeasurableSpace V] [AddCommGroup W] [Module 𝕜 W] [AddCommGroup U] [Module 𝕜 U]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

end General

variable {V W E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℂ E]

end VectorFourier
