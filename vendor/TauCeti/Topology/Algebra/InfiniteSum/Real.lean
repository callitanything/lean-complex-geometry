/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/InfiniteSum/Real.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic

/-!
# Real summability, finite repetitions, unbounded weights, and tails of nonnegative series

A summable real sequence `a` remains summable after multiplication by suitable weights
`c n ≥ 1` tending to infinity: no summable sequence decays at a slowest possible rate. This is
the standard device for rescaling an absolutely convergent series of products `x n * y n` so that
one factor tends to zero while the other stays absolutely summable.

The weights count the blocks into which the tails of `|a|` are cut: `c n` is one more than the
number of indices `k` with `N k ≤ n`, where the tail of `|a|` beyond `N k` is at most `2⁻ᵏ`.

Natural multiplicities can also be expressed by repeating each nonnegative real term
through a finite fiber. Summability of the repeated family is equivalent to summability of
the original family weighted by those multiplicities.

A sum of two nonnegative real families is summable exactly when both are, so for nonnegative
`μ` and `ν` the weights `μᵢ + νⱼ + 1` are square summable against a family exactly when `μᵢ + 1`
and `νⱼ + 1` both are. If `x n + ∑_{i<n} z i` converges for nonnegative sequences `x` and `z`,
then so do `x` and `∑ z`. A summable real family times a bounded one is summable, so a
summable real family is square summable. Mixing families `ν i`, each nonnegative and summing
to one, with nonnegative weights `a i` summing to `A` gives a family summing to `A`.

Capping a summable real family by eventually nonnegative values keeps it summable, and the
positive parts of the differences sum to the uncapped sum minus the sum of the minima.

A square-summable real family is eventually small: `b i * C ≤ 1` for all but finitely many
`i`, for any fixed real `C`.

Countably many continuous real functions on a `σ`-compact space have positive weights making
their weighted series summable at every point.

The tails `∑_{m > n} a m` of a nonnegative summable sequence decrease, and satisfy a discrete
analogue of the power-rule integral identity for tails.

The finite binomial expansion is also expressed as an infinite sum over the natural numbers
(`TauCeti.hasSum_choose_mul_pow_mul_pow`). For `x, s ≥ 0`, it equates the summability of the
double series `∑ (n choose k) aₙ x^(n-k) sᵏ` with that of `∑ aₙ (x + s)ⁿ`.

## Main results

* `Summable.exists_tendsto_atTop_summable_mul`: weights `c n ≥ 1` with `c n → ∞` and
  `∑ n, c n * a n` summable.
* `Summable.mul_of_abs_le`: a summable family times a bounded family is summable.
* `Summable.sq`: a summable family is square summable.
* `Summable.min_of_eventually_nonneg`, `Summable.tsum_max_sub_zero_eq`: capping a summable
  family by eventually nonnegative values keeps it summable, and the positive parts of
  `f i - c i` sum to `∑' i, f i - ∑' i, min (f i) (c i)`.
* `Antitone.tendsto_zero_of_summable_mul`: an antitone sequence `b` with `∑ a n * b n`
  convergent and `∑ a n` divergent tends to zero.
* `Summable.prod_mul_of_hasSum_one`, `HasSum.tsum_mul_of_hasSum_one`: mixing nonnegative
  families `ν i` summing to one with nonnegative summable weights `a i` gives a summable family
  on the product, and the mixture `∑' i, a i * ν i m` sums to `∑' i, a i`.
* `TauCeti.exists_pos_forall_summable_mul`: positive weights `c i` making `∑' i, c i * F i x`
  summable everywhere, for countably many continuous real functions `F i` on a `σ`-compact space.
* `Summable.antitone_tsum_Ioi`: the tails `∑_{m > n} a m` of a nonnegative summable sequence
  decrease with `n`.
* `Summable.mul_pow_tsum_Ioi`: the sequence `a m * (∑_{j > m} a j) ^ k` is summable for a
  nonnegative summable sequence `a`.
* `Summable.tsum_Ioi_mul_pow_tsum_Ioi_le`: the estimate
  `∑_{m > n} a m * (∑_{j > m} a j) ^ k ≤ (∑_{m > n} a m) ^ (k + 1) / (k + 1)` for a nonnegative
  summable sequence `a`, the discrete counterpart of `∫_x^∞ a Ψ ^ k = Ψ x ^ (k + 1) / (k + 1)` for
  `Ψ x = ∫_x^∞ a`.
* `TauCeti.summable_add_iff_of_nonneg`: a sum of two nonnegative families is summable exactly
  when both are.
* `TauCeti.summable_and_tendsto_of_tendsto_add_sum`: if `x n, z i ≥ 0` and
  `x n + ∑_{i<n} z i` converges, then `z` is summable and `x` converges.
* `TauCeti.summable_mul_pow_of_le`: weighted powers with nonnegative real weights stay summable
  when the nonnegative radius decreases.
* `TauCeti.summable_sigma_fin_iff`: repeating each nonnegative term `m i` times is summable
  exactly when `∑ i, m i * a i` is.
* `TauCeti.eventually_mul_le_one_of_summable_sq`: a square-summable family eventually satisfies
  `b i * C ≤ 1`.
* `Filter.Tendsto.exists_summable_mul_div_pow`: if `r : ι → ℝ` tends to infinity along
  `Filter.cofinite`, then for any natural multiplicities `m : ι → ℕ` there exist exponents
  `p : ι → ℕ` such that `∑' i, m i * (R / r i) ^ (p i + 1) < ∞` for every `R > 0`.
* `TauCeti.summable_pow_natAbs`, `TauCeti.tsum_pow_natAbs`,
  `TauCeti.tsum_ite_eq_zero_pow_natAbs`, `TauCeti.tendsto_tsum_ite_eq_zero_pow_natAbs`: summability,
  sum `(1 + r) * (1 - r)⁻¹`, nonzero-mode sum `2 * (r * (1 - r)⁻¹)`, and limit along `𝓝[≥] 0` of
  the bilateral geometric series `r ^ k.natAbs` on `ℤ` for `0 ≤ r < 1`.
* `TauCeti.tsum_neg_one_pow_div_factorial_mul_descFactorial`: the alternating series of the
  falling factorials of `a`, `∑ₖ (-1)ᵏ a (a - 1) ⋯ (a - k + 1) / k!`, is `1` if `a = 0` and `0`
  otherwise.
* `TauCeti.cauchySeq_of_eventually_dist_le_of_summable`: a sequence whose steps are eventually
  bounded by a summable sequence is Cauchy.
* `TauCeti.summable_and_tsum_le_of_shell_bounds`: a nonnegative family whose shells have partial
  sums bounded by a summable sequence is summable, with total at most the sum of the bounds.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, Theorem 15.9 (indexed
  geometric-tail exponent selection for Weierstrass canonical products).
-/

public section

open Filter Finset
open scoped Topology NNReal

section Tail

variable {a : ℕ → ℝ}

end Tail

namespace TauCeti

private lemma pow_neg_succ_natAbs (r : ℝ) :
    (fun n : ℕ ↦ r ^ (-(n + 1 : ℤ)).natAbs) = fun n : ℕ ↦ r * r ^ n := by
  ext n; rw [(by omega : (-(n + 1 : ℤ)).natAbs = n + 1), pow_succ']

/-- For `0 ≤ r < 1`, the bilateral geometric series `k ↦ r ^ k.natAbs` on `ℤ` is summable. -/
theorem summable_pow_natAbs {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable fun k : ℤ ↦ r ^ k.natAbs :=
  Summable.of_nat_of_neg_add_one (summable_geometric_of_lt_one hr₀ hr₁)
    (pow_neg_succ_natAbs r ▸ (summable_geometric_of_lt_one hr₀ hr₁).mul_left r)

/-- For `0 ≤ r < 1`, `k ↦ r ^ k.natAbs` on `ℤ` sums to `(1 + r) * (1 - r)⁻¹`. -/
theorem tsum_pow_natAbs {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (∑' k : ℤ, r ^ k.natAbs) = (1 + r) * (1 - r)⁻¹ := by
  have h1 : (fun n : ℕ ↦ r ^ (n : ℤ).natAbs) = fun n : ℕ ↦ r ^ n := by ext n; simp
  rw [tsum_of_nat_of_neg_add_one (h1 ▸ summable_geometric_of_lt_one hr₀ hr₁)
    (pow_neg_succ_natAbs r ▸ (summable_geometric_of_lt_one hr₀ hr₁).mul_left r), h1,
    pow_neg_succ_natAbs, tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁]; ring

/-- For `0 ≤ r < 1`, the nonzero modes of `r ^ k.natAbs` sum to `2 * (r * (1 - r)⁻¹)`. -/
theorem tsum_ite_eq_zero_pow_natAbs {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (∑' k : ℤ, if k = 0 then (0 : ℝ) else r ^ k.natAbs) = 2 * (r * (1 - r)⁻¹) := by
  have hite := (summable_pow_natAbs hr₀ hr₁).tsum_eq_add_tsum_ite (0 : ℤ)
  rw [tsum_pow_natAbs hr₀ hr₁, Int.natAbs_zero, pow_zero] at hite
  have : 1 - r ≠ 0 := sub_ne_zero.2 hr₁.ne'; field_simp at hite ⊢; linarith

/-- Along `𝓝[≥] 0`, the nonzero-mode bilateral geometric sum `∑'_{k ≠ 0} r ^ |k|` tends to `0`. -/
theorem tendsto_tsum_ite_eq_zero_pow_natAbs :
    Tendsto (fun r : ℝ ↦ ∑' k : ℤ, if k = 0 then (0 : ℝ) else r ^ k.natAbs) (𝓝[≥] 0) (𝓝 0) :=
  ((by simpa using (((tendsto_id (α := ℝ)).mul (((tendsto_const_nhds (x := (1 : ℝ))).sub
      tendsto_id).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0))).const_mul 2) :
      Tendsto (fun r : ℝ ↦ 2 * (r * (1 - r)⁻¹)) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds).congr'
    (eventually_of_mem (Ico_mem_nhdsGE zero_lt_one) fun _ hr ↦
      (tsum_ite_eq_zero_pow_natAbs hr.1 hr.2).symm)

end TauCeti
