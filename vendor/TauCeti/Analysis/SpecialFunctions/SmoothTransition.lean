/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/SpecialFunctions/SmoothTransition.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The smooth transition function and cutoffs near zero

Mathlib's `Analysis/SpecialFunctions/SmoothTransition.lean` proves that
`Real.smoothTransition` is smooth and equals one on `[1, ∞)`, but states no derivative values.
This file records that its derivative vanishes on the closed rays `(-∞, 0]` and `[1, ∞)`,
including the transition endpoints, so that the derivative is compactly supported. Being continuous,
it is then bounded, which bounds the gradients of cutoffs built from `Real.smoothTransition`. It is
also integrable with integral one, so its rescalings `t ↦ c ψ'(c (a - t))` are approximate
identities; together with the chain rule and local Lipschitz continuity of `ψ (c (u - t))`, this
is what is needed to smooth the indicator of a superlevel set `{u > t}`. The one-sided rescalings
`y ↦ c ψ'(c (y - a))`, supported in `[a, a + c⁻¹]`, converge at every Lebesgue point: if the mean
oscillation of `u` about `v` on `closedBall a r` tends to zero, then
`∫ c ψ'(c (y - a)) u y dy → v` as `c → ∞`. Pairing a function with the derivative of a smooth
step `ψ (c (y - a))` therefore recovers its Lebesgue value at `a`. The radial cutoffs
`x ↦ ψ(a + b ‖x - c‖²)` on a real inner product space are treated in
`TauCeti.Analysis.SpecialFunctions.SmoothTransition.Radial`.

It also uses the smooth transition to cut a function off near zero. For `m > 0` and a function
`g : ℝ → ℝ`, `TauCeti.positiveCutoff m g` is the product of `g` with a smooth transition from `0`
to `1` on `[m/4, m/2]`. It vanishes for `t ≤ m/4` and agrees with `g` for `t ≥ m/2`, so it is a
globally defined replacement for a function such as `t ↦ 1/t` or `Real.log` that is only well
behaved on `(0, ∞)`. If `g` is `C¹` on `(0, ∞)` then the cutoff is `C¹` on `ℝ`, and if `g'` is
bounded on `[m, ∞)` then the derivative of the cutoff is bounded on `ℝ`; these are the hypotheses
of chain rules for Sobolev functions. Finally, rescaling the smooth transition gives a smooth
nonincreasing step from any value `v ≥ 0` down to `0` across an interval `[a, b]`. A smooth
plateau, built from two smooth transitions, is equal to `1` on `[a + δ, b - δ]` and vanishes outside
`(a, b)`; integrating it gives such a step with slope at most `τ` whenever
`v < τ (b - a)`, which is the best possible bound, since the mean slope of the step is
`v / (b - a)`. Translating and reflecting the smooth transition also gives three cutoffs summing to
one, supported near `+∞`, near `-∞` and on a bounded interval, with bounded derivatives.

The derivative supremum bounds are adapted from Giada Franz’s formalization in
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory),
`ForTauCeti/Geometry/Manifold/Riemannian/Surface/LogCutoff/Profile.lean`.

## Main declarations

* `expNegInvGlue.lt_one`: `expNegInvGlue x < 1`.
* `expNegInvGlue.hasDerivAt`: the derivative of `expNegInvGlue` at `x` is
  `x⁻² expNegInvGlue x`.
* `expNegInvGlue.le_factorial_mul_pow`: `expNegInvGlue x ≤ n! xⁿ` for `0 ≤ x`.
* `expNegInvGlue.hasFDerivAt_norm_sq`: on a real inner product space, the derivative of
  `x ↦ expNegInvGlue (‖x‖²)` at `x` is `‖x‖⁻⁴ expNegInvGlue (‖x‖²) · 2 ⟪x, ·⟫`.
* `Real.smoothTransition.one_sub`: reflection exchanges the two plateaus.
* `Real.smoothTransition.half` and `Real.smoothTransition.hasDerivAt_half`: at the midpoint `1 / 2`
  the smooth transition is `1 / 2` and has slope `2`.
* `Real.smoothTransition.iteratedDeriv_eq_zero_of_notMem_Ioo`: every derivative of positive order
  vanishes outside `(0, 1)`, so the transition is flat at both ends.
* `Real.smoothTransition.exists_le_mul_abs_pow`: `Real.smoothTransition x ≤ C |x| ^ n`, so the
  transition vanishes at `0` faster than every power.
* `Real.smoothTransition.deriv_nonneg`: the derivative is nonnegative.
* `Real.smoothTransition.bddAbove_range_deriv`, `Real.smoothTransition.deriv_le_iSup` and
  `Real.smoothTransition.iSup_deriv_nonneg`: the derivative has a nonnegative finite supremum.
* `Real.smoothTransition.mul_deriv_nonneg` and `Real.smoothTransition.mul_deriv_le_deriv`:
  multiplying the derivative by its argument gives a value between zero and the derivative.
* `Real.smoothTransition.abs_le_one`: `|Real.smoothTransition x| ≤ 1`.
* `Real.smoothTransition.exists_forall_norm_iteratedDeriv_le`: every derivative of the smooth
  transition is bounded.
* `Real.smoothTransition.ofReal_abs_mul_le`: `ofReal (|Real.smoothTransition x| b) ≤ ofReal b`
  for `0 ≤ b`.
* `Real.smoothTransition.abs_one_sub_le_one`: `|1 - Real.smoothTransition x| ≤ 1`.
* `Real.smoothTransition.deriv_of_nonpos`: `deriv Real.smoothTransition x = 0` for `x ≤ 0`.
* `Real.smoothTransition.deriv_of_one_le`: `deriv Real.smoothTransition x = 0` for `1 ≤ x`.
* `Real.smoothTransition.deriv_comp_sub_const_of_notMem_Ioo`: the shift
  `s ↦ Real.smoothTransition (s - c)` has derivative zero off `(c, c + 1)`.
* `Real.smoothTransition.abs_deriv_comp_sub_const_le`: a bound on the derivative also bounds the
  derivative of every shift.
* `Real.smoothTransition.hasCompactSupport_deriv`: the derivative is compactly supported.
* `Real.smoothTransition.deriv_deriv_of_neg`: the second derivative vanishes on the negative
  half-line.
* `Real.smoothTransition.exists_forall_norm_deriv_le` and
  `Real.smoothTransition.exists_forall_norm_deriv_deriv_le`: the first two derivatives are bounded.
* `Real.smoothTransition.differentiable_deriv`: the derivative is differentiable.
* `Real.smoothTransition.abs_deriv_mul_mul_le`: `|ψ'(a t) (a y)| ≤ M C` when `M` bounds `ψ'`,
  `0 ≤ C` and `|y| ≤ C |t|`.
* `Real.smoothTransition.mul_mul_norm_neg_inv_mul_deriv_smul_sq_le`: for the derivative `β'` in
  `s` of the cutoff `ψ((s - a) / (b - a))` of a neck and the supremum `M` of `ψ'`, if `0 < D` and
  `ρ ≤ D` then `D (ρ ‖-(β' / D) θ‖²) ≤ (M / (b - a))² ‖θ‖²`.
* `Real.smoothTransition.integral_deriv`: the derivative has integral one.
* `Real.smoothTransition.setIntegral_Icc_deriv`, `Real.smoothTransition.setIntegral_deriv_le_one`:
  its integral over an interval containing `[0, 1]` is one, and over any set at most one.
* `Real.smoothTransition.lintegral_ofReal_mul_deriv`: `∫_ℝ c ψ'(c (a - t)) dt = 1` for `c > 0`.
* `Real.smoothTransition.integral_mul_deriv_mul_sub`: `∫_ℝ c ψ'(c (y - a)) dy = 1` for `c > 0`.
* `Real.smoothTransition.integral_deriv_mul_sub`: `∫_ℝ ψ'(c y - a) dy = |c|⁻¹`.
* `Real.smoothTransition.lintegral_ofReal_deriv_mul_sub` and
  `Real.smoothTransition.lintegral_ofReal_deriv_sub_mul`: `∫⁻_ℝ ψ'(± (c y - a)) dy = |c|⁻¹`.
* `Real.smoothTransition.measurable_ofReal_mul_deriv_mul_sub_mul` and
  `Real.smoothTransition.lintegral_lintegral_ofReal_mul_deriv_mul_sub_mul`: the weight
  `(t, x) ↦ c ψ'(c (t - g x)) w x` is measurable, and integrating it over `x` and `t` gives `∫ w`.
* `Real.smoothTransition.tendsto_integral_deriv_mul_sub_mul`: `∫_ℝ ψ'(c y - T) a y dy` tends to
  `|c|⁻¹ a₀` as `T → ∞` when `a (c⁻¹ σ) → a₀` as `σ → ∞`.
* `Real.smoothTransition.integrable_mul_deriv_mul_sub_smul`: its product with a function
  integrable on `closedBall a c⁻¹` is integrable.
* `Real.smoothTransition.tendsto_indicator`: the smoothed superlevel functions
  `ψ ((n + 1) (f - t))` converge pointwise to the indicator of `{f > t}`.
* `Real.smoothTransition.tendsto_prod_indicator`: the products `∏ k, ψ ((n + 1) (u k - τ k))`
  converge pointwise to the indicator of `{x | ∀ k, τ k < u k x}`.
* `Real.smoothTransition.tendsto_integral_prod`: for a finite measure, the integrals of these
  products converge to the measure of `{x | ∀ k, τ k < u k x}`.
* `Real.smoothTransition.enorm_sub_indicator_le_one`: `ψ y` differs from the indicator of any set
  by at most `1`.
* `Real.smoothTransition.tendsto_integral_mul_deriv_mul_sub_smul`: at a Lebesgue point `a` of `u`
  with value `v`, `∫ c ψ'(c (y - a)) u y dy → v` as `c → ∞`.
* `HasFDerivAt.smoothTransition` and `HasDerivAt.smoothTransition`: the chain rule for `ψ ∘ f`.
* `HasDerivAt.deriv_smoothTransition`: the chain rule for `ψ' ∘ f`.
* `DifferentiableAt.enorm_fderiv_smoothTransition_mul_sub`: for `c ≥ 0`,
  `‖d(ψ(c (t - u)))‖ = c ψ'(c (t - u)) ‖du‖`.
* `LocallyLipschitzOn.smoothTransition_mul_sub`: `ψ (c (u - t))` is locally Lipschitz on `s`
  when `u` is.
* `TauCeti.positiveCutoff`: the cutoff of `g` near zero.
* `TauCeti.contDiff_positiveCutoff`: the cutoff of a function that is `C¹` on `(0, ∞)` is `C¹`.
* `TauCeti.exists_nnnorm_deriv_positiveCutoff_le`: its derivative is bounded when `g'` is bounded
  on `[m, ∞)`.
* `TauCeti.neckCutoff`: the cutoff `s ↦ ψ (1 + a s)`, equal to `1` where `0 ≤ a s` and to `0` where
  `1 + a s ≤ 0`, with derivative at most `|a|` times a bound for `ψ'`. These cutoffs splice
  right inverses along a neck of length `2 R`, with slope `O(1 / R)`.
* `TauCeti.abs_neckCutoff_le_add` and `TauCeti.abs_deriv_neckCutoff_le_add`: the neck cutoff and
  its derivative are at most `1 + |a| L`, for the supremum `L` of `ψ'`.
* `TauCeti.abs_one_sub_neckCutoff_le_one` and `TauCeti.abs_deriv_one_sub_neckCutoff`: the
  complementary cutoff `1 - neckCutoff a` is bounded by `1`, and its derivative is that of the neck
  cutoff up to sign.
* `TauCeti.neckCutoff_neg_two_div_eq_one`, `TauCeti.neckCutoff_neg_two_div_eq_zero` and their
  `two_div` counterparts: where the neck cutoffs for `a = ∓ 2 / R` equal `1` and vanish.
* `TauCeti.slowCutoff`: the slowly varying cutoff `s ↦ ψ (2 s / R - 1)`, the right neck cutoff
  shifted by `R`, equal to `0` below `R / 2` and to `1` beyond `R`, with slope `O(1 / R)`. It cuts
  off the cylinder section transferred to an end when a cylinder is glued into it.
* `TauCeti.exists_contDiff_antitone_cutoff`: a smooth nonincreasing step from a value `v ≥ 0` on
  `(-∞, a]` down to `0` on `[b, ∞)`, positive on `(-∞, b)` when `v > 0`.
* `TauCeti.exists_contDiff_plateau`: a smooth function with values in `[0, 1]`, vanishing outside
  `(a, b)` and equal to `1` on `[a + δ, b - δ]`.
* `TauCeti.exists_contDiff_antitone_cutoff_abs_deriv_le`: such a step whose slope is at most `τ`,
  for every `v < τ (b - a)`.
* `TauCeti.exists_contDiff_odd_truncation`: a smooth odd function equal to the identity on
  `[-r, r]`, to `±1` on `±[R, ∞)`, with the sign of its argument.
* `TauCeti.exists_cutoffs_add_add_eq_one`: three smooth cutoffs summing to one, vanishing for
  `s ≤ R`, for `s ≥ -R` and outside `(-(R + 1), R + 1)`, with derivatives bounded by a common
  constant and supported in `[-(R + 1), R + 1]`.
* `TauCeti.cutMap`: a map `u` of `ℝ × ℝ` cut off to loops `x₋` for `s ≤ -(T + 1)` and `x₊` for
  `s ≥ T + 1`, equal to `u` for `|s| ≤ T` and at least as close to `x±` as `u` on each half
  (`TauCeti.dist_cutMap_le_neg`, `TauCeti.dist_cutMap_le_pos`).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff ENNReal NNReal Topology Nat

namespace expNegInvGlue

end expNegInvGlue

namespace TauCeti

end TauCeti

namespace Real.smoothTransition

/-- `x + (1 - smoothTransition x)` is at least `x`. -/
theorem le_add_one_sub (x : ℝ) : x ≤ x + (1 - smoothTransition x) := by
  linarith [le_one x]

/-- `x + (1 - smoothTransition x)` is nonzero for `x ≥ 0`. -/
theorem add_one_sub_ne_zero {x : ℝ} (hx : 0 ≤ x) : x + (1 - smoothTransition x) ≠ 0 := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  · exact (h.trans_le (le_add_one_sub x)).ne'

end Real.smoothTransition

namespace TauCeti

/-- A smooth nonincreasing step down from a value `v ≥ 0` to `0`: for `a < b` there is a smooth
antitone function `μ ≥ 0` equal to `v` on `(-∞, a]` and to `0` on `[b, ∞)`. When `v > 0` it is
positive on `(-∞, b)`, so `b` is exactly where it reaches `0`. -/
theorem exists_contDiff_antitone_cutoff {a b v : ℝ} (hab : a < b) (hv : 0 ≤ v) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ Antitone μ ∧ (∀ r, 0 ≤ μ r) ∧ (∀ r, b ≤ r → μ r = 0) ∧
      (∀ r ≤ a, μ r = v) ∧ (0 < v → ∀ r < b, 0 < μ r) := by
  have hba : 0 < b - a := sub_pos.2 hab
  refine ⟨fun r ↦ v * (1 - Real.smoothTransition ((r - a) / (b - a))),
    contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))),
    fun r s hrs ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) hba.le)) _) hv,
    fun r ↦ mul_nonneg hv (sub_nonneg.2 (Real.smoothTransition.le_one _)),
    fun r hr ↦ ?_, fun r hr ↦ ?_, fun hv r hr ↦ ?_⟩
  · have h : 1 ≤ (r - a) / (b - a) := (one_le_div hba).2 (by linarith)
    simp only [Real.smoothTransition.one_of_one_le h, sub_self, mul_zero]
  · have h : (r - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
    simp only [Real.smoothTransition.zero_of_nonpos h, sub_zero, mul_one]
  · have h : (r - a) / (b - a) < 1 := (div_lt_one hba).2 (by linarith)
    exact mul_pos hv (sub_pos.2 (Real.smoothTransition.lt_one_of_lt_one h))

end TauCeti

namespace TauCeti

section CutMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

end CutMap

end TauCeti
