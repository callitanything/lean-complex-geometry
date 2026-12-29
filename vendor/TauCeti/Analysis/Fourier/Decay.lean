/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Fourier/Decay.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierTransformDeriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Decay of Fourier transforms and Fourier coefficients of smooth functions

A smooth compactly supported function is a Schwartz function, so its Fourier transform is again a
Schwartz function and therefore decays faster than every negative power of `‖v‖`. This file records
that decay in the elementary form `‖v‖ ^ k * ‖𝓕 f v‖ ≤ C`, which is the shape a Fourier transform
is used in when it weights a comparison test. Without smoothness or compact support, integrating by
parts `N` times gives the explicit bound `(2π ‖w‖) ^ N ‖𝓕 f w‖ ≤ ∫ ‖D^N f‖` when the
derivatives below order `N` are differentiable and those up to order `N` are integrable. The file
also records the angular-frequency form
`∫ exp(-i ⟪v, ξ⟫) f v dv = 𝓕 f ((2π)⁻¹ ξ)` of the Fourier transform, whose integrand is
integrable whenever `f` is.

The periodic analogue concerns Fourier coefficients on `AddCircle T`. Integrating by parts over a
period, with no boundary term by periodicity, multiplies the `n`-th Fourier coefficient by
`2πin / T` for each derivative. A `C^k` function on the circle therefore has Fourier coefficients
of size `O(|n| ^ (-k))`. This is what makes smooth functions act boundedly, by multiplication, on
the Fourier-coefficient Sobolev spaces of the circle. A function extending holomorphically to a
strip around the real axis has exponentially decaying Fourier coefficients, by Cauchy's theorem.

## Main declarations

* `TauCeti.exists_norm_pow_mul_norm_fourier_le`: for every exponent `k`, the Fourier transform of a
  smooth compactly supported function on a finite-dimensional real inner product space satisfies
  `‖v‖ ^ k * ‖𝓕 f v‖ ≤ C` for some `C > 0`.
* `TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le`: the same decay with the weight
  `(1 + ‖v‖) ^ k`.
* `TauCeti.norm_fourier_le_integral_norm_half_period_translate_sub`: for integrable `f` and
  `w ≠ 0`, `‖𝓕 f w‖ ≤ ½ ∫ ‖f (v + h) - f v‖` with `h` of length `(2 ‖w‖)⁻¹`.
* `TauCeti.exists_norm_fourier_le_mul_one_add_norm_sq_rpow`: if the `L¹` distance between `f` and
  its translate by `h` is `O(‖h‖ ^ α)`, then `‖𝓕 f w‖ ≤ K (1 + ‖w‖²) ^ (-α / 2)`.
* `TauCeti.pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv`: if derivatives below order `N`
  are differentiable and those up to order `N` are integrable, then
  `(2π ‖w‖) ^ N ‖𝓕 f w‖ ≤ ∫ ‖D^N f‖`.
* `TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset`: if `f` is `C^N`, its closed
  support `tsupport f` is contained in any set `S` of finite outer volume and its derivatives of
  order at most `N` are bounded by `C`, then `(1 + ‖w‖) ^ N ‖𝓕 f w‖ ≤ 2 ^ N C vol(S)`.
* `TauCeti.norm_fourier_le_of_tsupport_subset`: the same bound when the derivatives are bounded by
  `C ⟨2π w⟩ ^ m` at the frequency `w`, in the form `‖𝓕 f w‖ ≤ C' ⟨w⟩ ^ (|m| - N)`.
* `TauCeti.exists_norm_fourier_le_of_tsupport_subset`: for a family `f i w` with closed supports
  in one set of finite volume and derivatives of every order bounded by `B_p ⟨2π w⟩ ^ m`, the
  uniform bound `‖𝓕 (f i w) w‖ ≤ C ⟨w⟩ ^ (-r)` with `r` larger than the dimension.
* `TauCeti.fourier_fderiv_apply`: the Fourier transform of the directional derivative `∂_v f` of an
  integrable differentiable function with integrable derivative is `2πi ⟪w, v⟫ 𝓕 f w`.
* `TauCeti.integral_exp_smul_eq_fourier`: the integral `∫ exp(-i ⟪v, ξ⟫) f v dv` in angular
  frequency is the Fourier transform `𝓕 f ((2π)⁻¹ ξ)`.
* `TauCeti.integrable_exp_neg_inner_smul`: multiplying an integrable function by the phase
  `exp(-i ⟪v, ξ⟫)` keeps it integrable.
* `TauCeti.norm_exp_neg_inner_mul_I` and `TauCeti.hasLineDerivAt_exp_neg_inner_mul_I`: the phase
  `exp(-i ⟪v, ξ⟫)` has norm `1`, and its derivative along `w` is `-i ⟪w, ξ⟫ exp(-i ⟪v, ξ⟫)`.
* `TauCeti.integral_exp_smul_eq_of_hasLineDerivAt`: integration by parts against the phase, if
  `g'` is the derivative of `g` along `w`, then
  `∫ exp(-i ⟪v, ξ⟫) g' v dv = i ⟪w, ξ⟫ ∫ exp(-i ⟪v, ξ⟫) g v dv`.
* `TauCeti.exists_abs_pow_mul_norm_fourierCoeff_le`: if `f : AddCircle T → ℂ` is `C^k` as a
  periodic function on `ℝ`, then `|n| ^ k * ‖fourierCoeff f n‖ ≤ C` for some `C`.
* `TauCeti.summable_fourierCoeff_of_contDiff`: a `C²` function on the circle has summable Fourier
  coefficients, and `TauCeti.summable_fourierCoeffOn_circleMap_of_contDiff` states this for
  `θ ↦ φ(e^{iθ})` on `[0, 2π]`.
* `TauCeti.periodic_cexp_two_pi_mul_I_mul_div`: the Fourier monomial `z ↦ e^{2πinz/T}` on `ℂ` is
  `T`-periodic.
* `TauCeti.integral_eq_integral_add_mul_I_of_differentiableOn_strip`: the integral over a period of
  a periodic function holomorphic on a strip `|Im z| ≤ |y|` is unchanged by shifting the line of
  integration to `Im z = y`.
* `Function.Periodic.intervalIntegral_comp_add_eq_of_differentiable`: for an entire periodic
  function, the integral over a period of the line `ℝ + w` does not depend on `w : ℂ`.
* `TauCeti.norm_fourierCoeff_le_of_differentiableOn_strip`: if `f : AddCircle T → ℂ` extends to a
  periodic function holomorphic and bounded by `M` on the strip `|Im z| ≤ δ`, then
  `‖fourierCoeff f n‖ ≤ M e^{-2π |n| δ / T}`.
-/

public section

open scoped ContDiff FourierTransform

namespace TauCeti

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E] {f : V → E}

/-- The Fourier transform of a smooth compactly supported function decays faster than every power
of `(1 + ‖v‖)⁻¹`, because it is a Schwartz function. -/
theorem exists_one_add_norm_pow_mul_norm_fourier_le (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) (k : ℕ) : ∃ C : ℝ, ∀ v : V, (1 + ‖v‖) ^ k * ‖𝓕 f v‖ ≤ C := by
  have hcoe : ⇑(hsupp.toSchwartzMap hf) = f := funext (hsupp.toSchwartzMap_toFun hf)
  let g : SchwartzMap V E := 𝓕 (hsupp.toSchwartzMap hf)
  refine ⟨2 ^ k * (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) g,
    fun v ↦ ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl g v
  rwa [norm_iteratedFDeriv_zero, SchwartzMap.fourier_coe, hcoe] at h

open MeasureTheory Real in
/-- **Integration by parts.** If the derivatives of `f` below order `N` are differentiable
and its derivatives of order at most `N` are integrable, then
`(2π ‖w‖) ^ N ‖𝓕 f w‖ ≤ ∫ ‖D^N f‖`. -/
theorem pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv {N : ℕ}
    (hf : ∀ n < N, Differentiable ℝ (iteratedFDeriv ℝ n f))
    (hf' : ∀ n ≤ N, Integrable (iteratedFDeriv ℝ n f)) (w : V) :
    (2 * π * ‖w‖) ^ N * ‖𝓕 f w‖ ≤ ∫ v, ‖iteratedFDeriv ℝ N f v‖ := by
  have key := congrFun (Real.fourier_iteratedFDeriv_of_differentiable hf hf') w
  have hle : ‖𝓕 (iteratedFDeriv ℝ N f) w (fun _ ↦ w)‖ ≤
      (∫ v, ‖iteratedFDeriv ℝ N f v‖) * ‖w‖ ^ N := by
    refine ((𝓕 (iteratedFDeriv ℝ N f) w).le_opNorm _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
    exact Real.norm_fourier_le_integral_norm _ _
  have heq : ‖𝓕 (iteratedFDeriv ℝ N f) w (fun _ ↦ w)‖ =
      (2 * π * ‖w‖) ^ N * ‖𝓕 f w‖ * ‖w‖ ^ N := by
    rw [key, VectorFourier.fourierPowSMulRight_apply]
    simp only [neg_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul,
      norm_pow, norm_neg, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos pi_pos, Complex.norm_I, mul_one]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)]
    ring
  rcases eq_or_ne (‖w‖ ^ N) 0 with h | h
  · obtain ⟨hw, hN⟩ := pow_eq_zero_iff'.mp h
    rw [hw, mul_zero, zero_pow hN, zero_mul]
    exact integral_nonneg fun _ ↦ norm_nonneg _
  · exact le_of_mul_le_mul_right (heq ▸ hle) (lt_of_le_of_ne (by positivity) (Ne.symm h))

open MeasureTheory Real in
/-- **Explicit decay of the Fourier transform.** If `f` is `C^N`, its closed support `tsupport f`
is contained in any set `S` of finite outer volume, and its derivatives of order at most `N` are
bounded by `C`, then
`(1 + ‖w‖) ^ N ‖𝓕 f w‖ ≤ 2 ^ N * (C * vol(S))`. The constant depends on `f` only through `C`
and `S`, so the bound is uniform over families of functions with common such data. -/
theorem one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset {N : ℕ} (hf : ContDiff ℝ N f)
    {S : Set V} (hS' : volume S ≠ ⊤) (hfS : tsupport f ⊆ S) {C : ℝ}
    (hC : ∀ p ≤ N, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C) (w : V) :
    (1 + ‖w‖) ^ N * ‖𝓕 f w‖ ≤ 2 ^ N * (C * volume.real S) := by
  have hC0 : 0 ≤ C := (norm_nonneg (iteratedFDeriv ℝ 0 f 0)).trans
    (hC 0 (Nat.zero_le _) 0)
  have hT : MeasurableSet (tsupport f) := (isClosed_tsupport f).measurableSet
  have hT' : volume (tsupport f) ≠ ⊤ := measure_ne_top_of_subset hfS hS'
  suffices h : (1 + ‖w‖) ^ N * ‖𝓕 f w‖ ≤ 2 ^ N * (C * volume.real (tsupport f)) by
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (measureReal_mono hfS hS') hC0) (by positivity))
  have hbound (p : ℕ) (hp : p ≤ N) (x : V) :
      ‖iteratedFDeriv ℝ p f x‖ ≤ (tsupport f).indicator (fun _ ↦ C) x := by
    by_cases hx : x ∈ tsupport f
    · simpa [hx] using hC p hp x
    · rw [Set.indicator_of_notMem hx, Function.notMem_support.1
        fun h ↦ hx (support_iteratedFDeriv_subset p h), norm_zero]
  have hind : Integrable ((tsupport f).indicator fun _ ↦ C) := (integrable_indicator_iff hT).2
    (integrableOn_const hT')
  have hint : ∀ p ≤ N, Integrable (iteratedFDeriv ℝ p f) := fun p hp ↦
    hind.mono' (hf.continuous_iteratedFDeriv (by exact_mod_cast hp)).aestronglyMeasurable
      (ae_of_all _ (hbound p hp))
  have hle : ∀ p ≤ N, ∫ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C * volume.real (tsupport f) := fun p hp ↦ by
    refine (integral_mono (hint p hp).norm hind (hbound p hp)).trans_eq ?_
    rw [integral_indicator_const _ hT, smul_eq_mul, mul_comm]
  have h0 : ‖𝓕 f w‖ ≤ C * volume.real (tsupport f) :=
    (norm_fourier_le_integral_norm f w).trans (by simpa using hle 0 (Nat.zero_le _))
  rcases le_total ‖w‖ 1 with hw | hw
  · have h2 : (1 + ‖w‖) ^ N ≤ 2 ^ N := by gcongr; linarith
    exact mul_le_mul h2 h0 (norm_nonneg _) (by positivity)
  · have hN := (pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv
      (fun n hn ↦ hf.differentiable_iteratedFDeriv (by exact_mod_cast hn)) hint w).trans
      (hle N le_rfl)
    calc (1 + ‖w‖) ^ N * ‖𝓕 f w‖ ≤ (2 * ‖w‖) ^ N * ‖𝓕 f w‖ := by
          gcongr
          linarith
      _ = 2 ^ N * (‖w‖ ^ N * ‖𝓕 f w‖) := by ring
      _ ≤ 2 ^ N * ((2 * π * ‖w‖) ^ N * ‖𝓕 f w‖) := by
          gcongr
          nlinarith [two_le_pi]
      _ ≤ 2 ^ N * (C * volume.real (tsupport f)) := by gcongr

open MeasureTheory Real in
/-- **Fourier decay with a frequency-dependent bound.** If `f` is `C^N`, its closed support
`tsupport f` is contained in a set `S` of finite outer volume, and its derivatives of order at most
`N` are bounded by `C ⟨2π w⟩ ^ m`, then
`‖𝓕 f w‖ ≤ 2 ^ N C vol(S) (2π) ^ |m| ⟨w⟩ ^ (|m| - N)`. This is the form needed for a family of
functions indexed by a frequency `w`, such as rescaled slices of an amplitude, whose derivatives
grow like a power of `⟨2π w⟩`. -/
theorem norm_fourier_le_of_tsupport_subset {N : ℕ} (hf : ContDiff ℝ N f) {S : Set V}
    (hS' : volume S ≠ ⊤) (hfS : tsupport f ⊆ S) {C m : ℝ} (w : V)
    (hC : ∀ p ≤ N, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C * (1 + ‖(2 * π) • w‖ ^ 2) ^ (m / 2)) :
    ‖𝓕 f w‖ ≤ 2 ^ N * C * volume.real S * (2 * π) ^ |m| *
      (1 + ‖w‖ ^ 2) ^ (-((N : ℝ) - |m|) / 2) := by
  have h := one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset hf hS' hfS hC w
  have hw : (1 + ‖w‖ ^ 2) ^ ((N : ℝ) / 2) ≤ (1 + ‖w‖) ^ N := by
    simpa using one_add_norm_sq_rpow_le_one_add_norm_rpow w (Nat.cast_nonneg (α := ℝ) N)
  have h2π : (1 + ‖(2 * π) • w‖ ^ 2) ^ (m / 2) ≤ (2 * π) ^ |m| * (1 + ‖w‖ ^ 2) ^ (|m| / 2) := by
    refine (one_add_norm_smul_sq_rpow_le (by nlinarith [two_le_pi]) m w).trans ?_
    gcongr
    · nlinarith [sq_nonneg ‖w‖]
    · linarith [le_abs_self m]
  have hsplit : (1 + ‖w‖ ^ 2) ^ (|m| / 2) * (1 + ‖w‖ ^ 2) ^ (-(N : ℝ) / 2) =
      (1 + ‖w‖ ^ 2) ^ (-((N : ℝ) - |m|) / 2) := by
    rw [← Real.rpow_add (by positivity)]
    ring_nf
  have hF : ‖𝓕 f w‖ ≤
      2 ^ N * (C * (1 + ‖(2 * π) • w‖ ^ 2) ^ (m / 2) * volume.real S) *
        (1 + ‖w‖ ^ 2) ^ (-(N : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans (by rw [mul_comm]; exact h)
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 0 (Nat.zero_le N) 0))
    (by positivity)
  calc ‖𝓕 f w‖
      ≤ 2 ^ N * (C * ((2 * π) ^ |m| * (1 + ‖w‖ ^ 2) ^ (|m| / 2)) * volume.real S) *
          (1 + ‖w‖ ^ 2) ^ (-(N : ℝ) / 2) := hF.trans (by gcongr)
    _ = 2 ^ N * C * volume.real S * (2 * π) ^ |m| *
          ((1 + ‖w‖ ^ 2) ^ (|m| / 2) * (1 + ‖w‖ ^ 2) ^ (-(N : ℝ) / 2)) := by ring
    _ = _ := by rw [hsplit]

open MeasureTheory Real in
/-- **Uniform Fourier decay of a family.** Let `f i w` be smooth functions with closed supports in
a set `S` of finite outer volume, indexed by `i` and a frequency `w`. If for every order `p` their
derivatives of order `p` are bounded on `S` by `B_p ⟨2π w⟩ ^ m`, uniformly in `i` and `w`, then
their Fourier transforms at `w` are bounded by `C ⟨w⟩ ^ (-r)`, uniformly in `i`, for some `r`
larger than the dimension, so that the bound is integrable in `w`. -/
theorem exists_norm_fourier_le_of_tsupport_subset {ι : Type*} {f : ι → V → V → E}
    (hf : ∀ i w, ContDiff ℝ ∞ (f i w)) {S : Set V} (hS : volume S ≠ ⊤)
    (hfS : ∀ i w, tsupport (f i w) ⊆ S) {m : ℝ}
    (hB : ∀ p : ℕ, ∃ B : ℝ, ∀ i w, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ p (f i w) x‖ ≤ B * (1 + ‖(2 * π) • w‖ ^ 2) ^ (m / 2)) :
    ∃ C r : ℝ, (Module.finrank ℝ V : ℝ) < r ∧ ∀ i w,
      ‖𝓕 (f i w) w‖ ≤ C * (1 + ‖w‖ ^ 2) ^ (-r / 2) := by
  choose B hB using hB
  set N : ℕ := ⌈|m|⌉₊ + Module.finrank ℝ V + 1
  set B' := ∑ p ∈ Finset.range (N + 1), max (B p) 0
  refine ⟨2 ^ N * B' * volume.real S * (2 * π) ^ |m|, N - |m|, ?_, fun i w ↦ ?_⟩
  · simp only [N]
    push_cast
    linarith [Nat.le_ceil |m|]
  refine norm_fourier_le_of_tsupport_subset ((hf i w).of_le (by exact_mod_cast le_top)) hS
    (hfS i w) w fun p hp x ↦ ?_
  by_cases hx : x ∈ S
  · exact (hB p i w x hx).trans (mul_le_mul_of_nonneg_right ((le_max_left _ 0).trans
      (Finset.single_le_sum (f := fun p ↦ max (B p) 0) (fun _ _ ↦ le_max_right _ _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hp)))) (by positivity))
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦
      hx (hfS i w (tsupport_iteratedFDeriv_subset p h)), norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun p _ ↦ le_max_right _ _) (by positivity)

open MeasureTheory Real in
open scoped RealInnerProductSpace in
/-- **The Fourier transform of a directional derivative.** For an integrable differentiable
function `f` with integrable derivative, the Fourier transform of `x ↦ ∂_v f(x)` at `w` is
`2πi ⟪w, v⟫ 𝓕 f w`. -/
theorem fourier_fderiv_apply (hf : Integrable f) (h'f : Differentiable ℝ f)
    (hf' : Integrable (fderiv ℝ f)) (v w : V) :
    𝓕 (fun x ↦ fderiv ℝ f x v) w = ((2 * π * Complex.I * ⟪w, v⟫ : ℂ)) • 𝓕 f w := by
  rw [← Real.fourier_continuousLinearMap_apply hf', Real.fourier_fderiv hf h'f hf']
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply, smul_neg, neg_smul, neg_neg]
  rw [← Complex.coe_smul, smul_smul, innerSL_apply_apply]

section Circle

open Complex
open scoped Real Interval

variable {T : ℝ} [hT : Fact (0 < T)]

end Circle

section UnitCircle

open AddCircle
open scoped Real

end UnitCircle

end TauCeti
