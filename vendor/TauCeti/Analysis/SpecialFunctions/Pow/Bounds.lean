/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/SpecialFunctions/Pow/Bounds.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Elementary bounds on real powers

For `0 < x` and `|log x · y| ≤ 1`, `|x ^ y - 1| ≤ 2 |log x · y|`: a power with a small
logarithm is close to `1`. Likewise, for `0 < u` and any
exponent `p ∈ [p₁, p₂]`, `u ^ p ≤ u ^ p₁ + u ^ p₂`, which dominates `u ^ (Re s - 1)` for all
`u > 0` by the sum of its endpoint powers as `s` varies in a vertical strip `σ₁ ≤ Re s ≤ σ₂`.

A base at least `2` raised to a negative exponent of size at least `1` is at most `1 / 2`. This
is the shape in which the local ratio of an Euler factor is bounded away from `1`, so that the
denominator `1 - y ^ (-s)` stays bounded below. For a base `q ≥ 1` and natural numbers with
`2n < M`, `q ^ n √q ≤ q ^ (M / 2)`: this is how a count of at most `q ^ n √q` objects, each weighted
by `q ^ (-M / 2)`, is bounded by `1`, as for the step weights of Kneser's neighbour method.

The weight `t ^ (1 / log z) / log t` is antitone on `(1, z]`
(`Real.antitoneOn_rpow_inv_log_div_log`): as `t` grows to `z` the power grows by a factor at most
`exp (1 - log s / log t)`, which is at most `log t / log s`.

A negative power reverses a comparison up to a constant: if `0 < x ≤ a y` with `a ≥ 0` (so that
`a` and `y` are positive), then `y ^ (-q) ≤ a ^ q x ^ (-q)` for `q ≥ 0`. This dominates a
power `y ^ (-q)` by a shifted power such as `(T + |s|) ^ (-q)` when `T + |s|` is at most a
multiple of `y`, as in splitting an integral of a decaying integrand.

For nonnegative factors whose product is at least `t > 0`, splitting their common exponent
as `a + b` with `b ≤ 0` bounds the product of powers by `t ^ b` times the product of `a`-th powers.

The pointwise bound `TauCeti.one_add_abs_rpow_mul_exp_neg_le` controls an exponential weight
under a logarithmic lower bound by a real power of `1 + |x|`.

For any `θ < 1` and any exponent `β`, some base `τ ∈ (0, 1)` has `θ < τ ^ β`. This is how a
geometric ratio is chosen in iteration arguments, such as the absorption lemma.

For `0 < α` and `0 < b`, every multiple `c r ^ α` is at most `b` for some `r ∈ (0, 1]`. This is
how a small scale is chosen to absorb a term `c r ^ α X` into `X` in a priori estimates. Likewise,
for `0 < α`, every `c (ε ^ (1 + α) + ε ^ α)` is at most `b > 0` at some scale `ε ∈ (0, ε₀]`, as
when interpolation inequalities absorb a Hölder constant.

For `0 < c` and `1 < X₀`, a constant `K` in front of `X ^ B` is absorbed into a larger power:
`K X ^ B ≤ X ^ D y` for `X₀ ≤ X` and `c ≤ y`. This is how a growth bound and a lower bound at a
centre combine into the relative bound used by Jensen's and Landau's lemmas.

For `1 ≤ p`, the graph of `u ↦ u ^ p` on `[0, ∞)` lies above each of its tangent lines:
`v ^ p + p * v ^ (p - 1) * (u - v) ≤ u ^ p`, strictly so when `1 < p` and `u ≠ v`. Conversely,
for `0 ≤ p ≤ 1`, `u ≥ 0`, and `v > 0`, concavity reverses the inequality:
`u ^ p ≤ v ^ p + p * v ^ (p - 1) * (u - v)`. These are the convex and concave forms of
Bernoulli's inequality made homogeneous, giving first-order optimality tests and secant-tangent
comparisons for real powers.

For `t ∈ [0, 1]` and any exponent `r`, the sum `(1 - t) ^ r + t ^ r` is positive, so it can be
used as the normalizing denominator of a pair of weights.

If `1 ≤ C`, `D < n` and `C ^ (D / (n - D)) < B + 1`, then `(⌊C B⌋₊ + 1) ^ D < (B + 1) ^ n`. This
is the counting step of Siegel's lemma: it compares the integer points of a box with the cells
of a partition of the image of that box under `D` linear forms.

If `2 ≤ d ^ (p - 2)`, then `d ^ (-p) ≤ 1 / (2 d ^ 2)`. So when `d` is the reduced denominator of
a rational `q`, an error `|ξ - q|` strictly below `d ^ (-p)` is strictly below `1 / (2 d ^ 2)`,
which is the hypothesis of Legendre's theorem `Real.exists_rat_eq_convergent`.

If `2 ≤ q ≤ q'` and `q ^ p < q (q + q')`, then `q ^ (p - 1) < 2 q'`, so
`(p - 1) log q < log 2 + log q'`. Hence `t < log q' / log q` once `log 2 < (p - 1 - t) log q`.
This reads off the growth of consecutive continued-fraction denominators from the lower error
bound `1 / (q (q + q')) < |ξ - p / q|`.

For `s ≥ 0` the weight `(1 + ‖x‖) ^ s` on a seminormed group is subadditive up to the constant
`2 ^ s`. This is the weight inequality behind product estimates in weighted sequence spaces. The
weight `1 + ‖x‖` itself is submultiplicative: `1 + ‖x + y‖ ≤ (1 + ‖x‖) (1 + ‖y‖)`. For a
nonpositive exponent `p` and points at distance at most `1`, the weight `(1 + ‖x‖) ^ p` at `x`
is at most `2 ^ (-p)` times the weight at `y`; this compares a weight on a unit interval with its
value at an endpoint.

For nonpositive exponents `α ≤ 0`, `t ↦ t ^ α` is antitone on `(0, ∞)`, so unit-step differences
of the antiderivative `t ↦ t ^ (α + 1) / (α + 1)` bracket `x ^ α`:
`((x + 1) ^ (α + 1) - x ^ (α + 1)) / (α + 1) ≤ x ^ α` for every `0 < x` and `α ≤ 0`, and
`x ^ α ≤ (x ^ (α + 1) - (x - 1) ^ (α + 1)) / (α + 1)` for `1 ≤ x` and `-1 < α ≤ 0` (including the
endpoint `x = 1` where `(x - 1) ^ (α + 1) = 0`). Telescoping these bounds controls discrete power
sums `∑ j ^ α` in the sublinear regime `-1 < α ≤ 0`.

For every real exponent `β` and `0 ≤ t ≤ x`, `(x + t) ^ β ≤ max 1 (2 ^ β) * x ^ β`, bounding a
power of either sign uniformly across `[x, 2 * x]` as needed for derivative remainder bounds on
dyadic intervals.

For `0 < b` and `0 ≤ ε ≤ 1`, `b ^ ε - b ^ (-ε) ≤ 2 (b - 1) ε`. With `b = 2` this bounds the
length `(2 ^ ε - 2 ^ (-ε)) X` of the window `(2 ^ (-ε) X, 2 ^ ε X)` on which a sharp cutoff at
`X` and its smoothing at scale `ε` differ.

For a natural number `n ≤ x` and every real exponent `p`, `n ^ p ≤ max 1 (x ^ p)`. This bounds
all the weights `n ^ p` of a partial sum `∑_{n ≤ x}` at once, whatever the sign of `p`.

For `x ≥ 0`, `a > 0`, and either `x ≥ 1` or `⌊y⌋₊ < a`, the sum of roots `x ^ (1 / k)` over
`a ≤ k ≤ ⌊y⌋₊` is bounded by `(y + 1 - a)⁺ * x ^ (1 / a)`: the roots are nonincreasing in `k`
for `x ≥ 1`, while for `⌊y⌋₊ < a` the sum is empty. In particular, taking `y = Real.logb b x`
with `1 < b` satisfies `⌊y⌋₊ = 0 < a` automatically when `0 ≤ x < 1`.

For `0 < δ ≤ 1 / 2`, `δ ≤ ε / 2` and `θ ≤ 1`, `1 - ε ≤ (1 + δ)⁻¹ ^ θ` and
`((1 - δ) ^ θ)⁻¹ ≤ 1 + ε`. This turns a two-sided relative bound `(1 - δ) A ≤ B ≤ (1 + δ) A`
between positive quantities into a relative bound of size `ε` between their powers of exponent
`θ ≤ 1`, such as the negative powers of comparable operators.

For `0 ≤ x` and `0 < ε ≤ 1`, `log (x + 1) ≤ x ^ ε / ε`. Unlike Mathlib's `Real.log_le_rpow_div`
for `log x`, the shifted logarithm is dominated by the power of `x` itself, so a coefficient bound
`log (n + 1)` becomes a power bound `n ^ ε / ε` at every `n ≥ 0`. Applying `Real.log_le_rpow_div`
at exponent `ε / p` and raising both sides to the `p`-th power bounds the powers of the logarithm
on `x ≥ 1`: `(log x) ^ p ≤ (p / ε) ^ p * x ^ ε` for every `p ≥ 0`. The condition `1 ≤ x` is needed
both for `0 ≤ log x` and for the case `p = 0`, where the statement reduces to `1 ≤ x ^ ε`.

In a monotone real sequence `a : Fin n → ℝ` of terms at least `1` whose product is at most `V`,
the `i`-th term is at most the real root `V ^ (1 / (n - i))`, where `n - i ≥ 1` is the length of
the tail that term starts. This is the root form of `Fin.le_of_prod_le_pow_of_monotone`, in which
a bound on a product of ordered successive minima bounds each minimum.

## Main results

* `Real.abs_rpow_sub_one_le`: `|x ^ y - 1| ≤ 2 |log x · y|` for `0 < x` and `|log x · y| ≤ 1`.
* `Real.rpow_le_rpow_add_rpow_of_mem_Icc`: `u ^ p ≤ u ^ p₁ + u ^ p₂` for `0 < u` and
  `p ∈ Set.Icc p₁ p₂`.
* `Real.rpow_add_one_le_rpow_mul`: `x ^ (s + 1) ≤ X ^ s * x` for `0 < X ≤ x` and `s ≤ 0`.
* `Real.rpow_le_rpow_sub_mul_rpow_of_le`: `x ^ γ ≤ T ^ (γ - β) * x ^ β` for `0 ≤ x ≤ T`,
  `β ≤ γ` and `0 < γ`.
* `Real.rpow_neg_div_pow`: `(b ^ (-(p : ℝ) / q)) ^ q = 1 / b ^ p` for `b ≥ 0` and `q ≠ 0`.
* `Real.rpow_neg_div_lt_iff` and `Real.lt_rpow_neg_div_iff`: `b ^ (-p / q) < u ↔ 1 < u ^ q * b ^ p`
  and `u < b ^ (-p / q) ↔ u ^ q * b ^ p < 1` for `b > 0`, `u ≥ 0`, and `q ≠ 0`.
* `Real.sum_Icc_floor_rpow_one_div_le`:
  `∑ k ∈ Finset.Icc a ⌊y⌋₊, x ^ ((1 : ℝ) / k) ≤ max (y + 1 - a) 0 * x ^ ((1 : ℝ) / a)` for
  `x ≥ 0`, `a > 0`, and either `1 ≤ x` or `⌊y⌋₊ < a`.
* `Real.sum_Icc_floor_logb_rpow_one_div_le`: logarithmic-cutoff specialization of
  `Real.sum_Icc_floor_rpow_one_div_le` at `y = Real.logb b x` for `1 < b` and `0 ≤ x`.
* `Real.rpow_neg_le_half`: `y ^ (-s) ≤ 1 / 2` for `2 ≤ y` and `1 ≤ s`.
* `Real.pow_mul_sqrt_le_rpow_div_two`: `q ^ n √q ≤ q ^ (M / 2)` for `1 ≤ q` and `2n < M`.
* `Real.rpow_neg_le_mul_rpow_neg`: `y ^ (-q) ≤ a ^ q x ^ (-q)` for `0 < x ≤ a y`, `a ≥ 0` and
  `q ≥ 0`.
* `Real.finsetProd_rpow_add_le`: a positive lower bound for a product of nonnegative factors
  bounds the nonpositive part of a split exponent.
* `Real.exists_pos_lt_one_lt_rpow`: for `θ < 1` and any `β`, some `τ ∈ (0, 1)` has `θ < τ ^ β`.
* `Real.exists_mul_rpow_le_rpow_mul`: for `0 < c` and `1 < X₀`, some `D` has `K X ^ B ≤ X ^ D y`
  whenever `X₀ ≤ X` and `c ≤ y`.
* `Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow`,
  `Real.rpow_add_mul_rpow_sub_one_mul_sub_lt_rpow`, and
  `Real.rpow_le_rpow_add_mul_rpow_sub_one_mul_sub`: convex and concave tangent-line inequalities
  for `u ↦ u ^ p`.
* `Real.one_sub_rpow_add_rpow_pos`: `0 < (1 - t) ^ r + t ^ r` for `t ∈ [0, 1]`.
* `Real.floor_mul_add_one_pow_lt`: `(⌊C B⌋₊ + 1) ^ D < (B + 1) ^ n` for `1 ≤ C`, `D < n` and
  `C ^ (D / (n - D)) < B + 1`.
* `Real.rpow_neg_le_one_div_two_mul_sq`: `d ^ (-p) ≤ 1 / (2 d ^ 2)` for `2 ≤ d ^ (p - 2)`.
* `Real.lt_log_div_log_of_rpow_lt`: `t < log q' / log q` for `2 ≤ q ≤ q'`,
  `q ^ p < q (q + q')` and `log 2 < (p - 1 - t) log q`.
* `Real.rpow_le_rpow_sub_sub_one_rpow_div` and `Real.add_one_rpow_sub_rpow_div_le_rpow`: unit
  backward- and forward-difference bounds on `t ↦ t ^ (α + 1) / (α + 1)` comparing with `x ^ α`
  for `α ≤ 0`.
* `Real.rpow_add_one_sub_one_le_mul_sum_range`: the telescoped forward-difference bound
  `(n + 1) ^ β - 1 ≤ β ∑_{k < n} (k + 1) ^ (β - 1)` for `0 ≤ β ≤ 1`.
* `Real.add_rpow_le_max_two_rpow_mul`: `(x + t) ^ β ≤ max 1 (2 ^ β) * x ^ β` for `0 ≤ t ≤ x`
  and every real `β`.
* `Real.rpow_sub_rpow_neg_le`: `b ^ ε - b ^ (-ε) ≤ 2 (b - 1) ε` for `0 < b` and `0 ≤ ε ≤ 1`.
* `Real.natCast_rpow_le_max_one_rpow`: `n ^ p ≤ max 1 (x ^ p)` for a natural number `n ≤ x` and
  every real `p`.
* `Real.log_add_one_le_rpow_div`: `log (x + 1) ≤ x ^ ε / ε` for `0 ≤ x` and `0 < ε ≤ 1`.
* `Real.one_sub_le_inv_rpow_and_inv_rpow_le`: `1 - ε ≤ (1 + δ)⁻¹ ^ θ` and
  `((1 - δ) ^ θ)⁻¹ ≤ 1 + ε` for `0 < δ ≤ 1 / 2`, `δ ≤ ε / 2` and `θ ≤ 1`.
* `Real.antitoneOn_rpow_inv_log_div_log`: `t ^ (1 / log z) / log t` is antitone on `(1, z]`.
* `TauCeti.log_rpow_le_div_rpow_mul_rpow` and `TauCeti.log_pow_le_div_pow_mul_rpow`:
  `(log x) ^ p ≤ (p / ε) ^ p * x ^ ε` for `1 ≤ x`, `0 < ε` and a real `p ≥ 0` or a natural `p`.
* `TauCeti.sqrt_mul_log_sq_le_div_sq_mul_rpow`: `√x * (log x) ^ 2 ≤ (2 / ε) ^ 2 * x ^ (1 / 2 + ε)`
  for `1 ≤ x` and `0 < ε`.
* `TauCeti.one_add_norm_add_rpow_le`: `(1 + ‖x + y‖) ^ s ≤ 2 ^ s ((1 + ‖x‖) ^ s + (1 + ‖y‖) ^ s)`
  for `0 ≤ s`.
* `TauCeti.one_add_norm_add_le`: `1 + ‖x + y‖ ≤ (1 + ‖x‖) (1 + ‖y‖)`.
* `TauCeti.one_add_norm_smul_add_smul_le`: `1 + ‖a • y + b • z‖ ≤ (1 + A R + B) (1 + ‖z‖)` for
  `‖a‖ ≤ A`, `‖b‖ ≤ B` and `‖y‖ ≤ R`.
* `TauCeti.one_add_norm_add_rpow_le_mul`: `(1 + ‖x + y‖) ^ p ≤ (1 + ‖x‖) ^ |p| * (1 + ‖y‖) ^ p`
  for any `p : ℝ`.
* `TauCeti.one_add_norm_rpow_le_two_rpow_abs_mul_of_norm_sub_le_one`:
  `(1 + ‖x‖) ^ p ≤ 2 ^ |p| (1 + ‖y‖) ^ p` when `x` and `y` are at distance at most `1`.
* `TauCeti.abs_norm_add_rpow_sub_norm_rpow_le`: the elementary Brezis–Lieb inequality
  `|‖a + b‖ ^ p - ‖b‖ ^ p| ≤ ((1 + δ) ^ p - 1) ‖b‖ ^ p + (1 + δ⁻¹) ^ p ‖a‖ ^ p` for `0 ≤ p` and
  `0 < δ`.
* `TauCeti.rpow_mul_rpow_le_max`, `Prod.norm_fst_rpow_mul_norm_snd_rpow_le`, and
  `TauCeti.le_rpow_mul_rpow_mul_of_forall_pos`: `a ^ (1 - x) * b ^ x ≤ max a b` on `[0, 1]`, its
  product-seminorm corollary `‖p.1‖ ^ (1 - x) * ‖p.2‖ ^ x ≤ ‖p‖`, and right-continuity at `ε = 0`
  of `(M₀ + ε) ^ (1 - θ) * (M₁ + ε) ^ θ * C` for `θ ∈ [0, 1]`.
* `TauCeti.rpow_neg_one_add_div_le`: `(1 + u / q) ^ (-q) ≤ (1 + u / p) ^ (-p)` for `0 ≤ u` and
  `0 < p ≤ q`.
* `Fin.le_rpow_inv_of_prod_le_of_monotone`: `aᵢ ≤ V ^ (1 / (n - i))` for a monotone sequence
  `a : Fin n → ℝ` of terms at least `1` with `∏ⱼ aⱼ ≤ V`.
-/

public section

namespace Real

end Real

namespace TauCeti

/-- For `0 ≤ a`, `0 ≤ b`, and `x ∈ [0, 1]`, the geometric interpolant `a ^ (1 - x) * b ^ x` is at
most `max a b`. -/
theorem rpow_mul_rpow_le_max {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    a ^ (1 - x) * b ^ x ≤ max a b := by
  calc a ^ (1 - x) * b ^ x
      ≤ max a b ^ (1 - x) * max a b ^ x :=
        mul_le_mul (Real.rpow_le_rpow ha (le_max_left a b) (sub_nonneg.2 hx.2))
          (Real.rpow_le_rpow hb (le_max_right a b) hx.1)
          (Real.rpow_nonneg hb _) (Real.rpow_nonneg (ha.trans (le_max_left a b)) _)
    _ = max a b := by
        rw [← Real.rpow_add' (ha.trans (le_max_left a b)) (by simp), sub_add_cancel, Real.rpow_one]

/-- Continuity from the right of `(M₀ + ε) ^ (1 - θ) * (M₁ + ε) ^ θ * C` at `ε = 0` for
`θ ∈ [0, 1]`, used to pass Riesz–Thorin bounds from positive endpoint constants to nonnegative
ones. -/
theorem le_rpow_mul_rpow_mul_of_forall_pos {A M₀ M₁ θ C : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ ε > 0, A ≤ (M₀ + ε) ^ (1 - θ) * (M₁ + ε) ^ θ * C) :
    A ≤ M₀ ^ (1 - θ) * M₁ ^ θ * C := by
  have hcont : Continuous fun ε : ℝ ↦ (M₀ + ε) ^ (1 - θ) * (M₁ + ε) ^ θ * C :=
    (((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (sub_nonneg.2 hθ.2)).mul
      ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hθ.1)).mul continuous_const
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hle)

end TauCeti

/-- For `p` in a product of seminormed groups and `x ∈ [0, 1]`,
`‖p.1‖ ^ (1 - x) * ‖p.2‖ ^ x ≤ ‖p‖`. -/
theorem Prod.norm_fst_rpow_mul_norm_snd_rpow_le {E F : Type*} [SeminormedAddGroup E]
    [SeminormedAddGroup F] (p : E × F) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖p.1‖ ^ (1 - x) * ‖p.2‖ ^ x ≤ ‖p‖ := by
  rw [Prod.norm_def]
  exact TauCeti.rpow_mul_rpow_le_max (norm_nonneg p.1) (norm_nonneg p.2) hx
