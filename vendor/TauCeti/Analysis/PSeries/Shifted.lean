/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/PSeries/Shifted.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Pow.Summable
import Mathlib.Algebra.Ring.Semireal.Defs

/-!
# Shifted `p`-series

The weights `(1 + |n|) ^ r` are summable over `n : ℤ` for `r < -1`. This is the form in which the
`p`-series enters weighted sequence spaces. It follows from Mathlib's `Real.summable_abs_int_rpow`
(the unshifted series `∑ |n| ^ (-b)` for `1 < b`) by the general comparison
`Summable.const_add_rpow`: shifting a base that is positive outside a finite set by a constant
keeps a summable family of nonpositive powers summable.

For real translates of the naturals, `Real.summable_one_div_nat_add_pow_iff` gives the exact
convergence criterion for reciprocal natural powers.
`TauCeti.hasSum_one_div_sub_pow_add_one_div_add_pow` uses this criterion to split the paired
series into the nearest term and the remaining paired tail. In `ℝ≥0`,
`NNReal.summable_one_div_nat_add_one_rpow_iff` is the criterion for real powers of `1 / (n + 1)`.

A nonnegative sequence bounded by `E (m + n₀) ^ (e - s)` with `e ≤ 0 < 1 < s` has shifted tails
`∑ᵢ b (i + t)` of order `(t + n₀) ^ e`. In particular the tails `∑ᵢ (i + k)^{-(N + 2)}` of the
`p`-series with a natural exponent `N + 2` are `O(k^{-N})`.

For complex shifts, the terms `c / (k + w) ^ p` with `‖w‖ ≤ R` are at most `‖c‖ 2ᵖ / kᵖ` once
`k ≥ 2R`, so for `p ≥ 2` the series `∑ₖ c / (k + w) ^ p` converges uniformly on bounded sets.
Its summands use Lean's convention `x / 0 = 0` at the poles `w = -k`.

## Main results

* `Real.summable_one_div_nat_add_pow_iff` — `∑ n : ℕ, 1 / (n + a) ^ k` converges exactly when
  `1 < k`; `Real.summable_div_natCast_add_one_pow_three` is the cubic case `∑ c / (n + 1) ^ 3`.
* `Real.summable_one_div_mul_nat_add_pow_iff` — for `a ≠ 0`, `∑ n : ℕ, 1 / (a n + b) ^ k`
  converges exactly when `1 < k`.
* `NNReal.summable_one_div_nat_add_one_rpow_iff` — `∑ n : ℕ, (1 / (n + 1)) ^ r` converges in `ℝ≥0`
  exactly when `1 < r`.
* `TauCeti.summable_one_add_abs_int_rpow` — `∑ n : ℤ, (1 + |n|) ^ r` converges for `r < -1`.
* `TauCeti.tsum_nat_add_le_of_le_rpow` — a nonnegative sequence bounded by `E (m + n₀) ^ (e - s)`
  with `e ≤ 0` and `1 < s` has shifted tails `∑ᵢ b (i + t) ≤ E S (t + n₀) ^ e`.
* `TauCeti.tsum_inv_natCast_add_pow_le` — the tails `∑ᵢ (i + k)^{-(N + 2)}` of the `p`-series with
  natural exponent `N + 2` are at most `(∑ᵢ (i + 1)^{-2}) k^{-N}` for `k ≥ 1`.
* `TauCeti.norm_div_natCast_add_pow_le`, `TauCeti.hasSumUniformlyOn_div_natCast_add_pow`: the
  bound `‖c / (k + w) ^ p‖ ≤ ‖c‖ 2ᵖ / kᵖ` for `‖w‖ ≤ R ≤ k / 2`, and uniform convergence of
  `∑ₖ c / (k + w) ^ p` on bounded sets for `p ≥ 2`.
-/

public section

open Filter Set

namespace Real

end Real

namespace NNReal

end NNReal

namespace TauCeti

/-- The weights `(1 + |n|) ^ r` are summable over `ℤ` for `r < -1`. -/
theorem summable_one_add_abs_int_rpow {r : ℝ} (hr : r < -1) :
    Summable fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ r := by
  have h := Real.summable_abs_int_rpow (b := -r) (by linarith)
  rw [neg_neg] at h
  exact h.const_add_rpow (by linarith) ((Filter.eventually_cofinite_ne 0).mono fun n hn ↦
    abs_pos.2 (Int.cast_ne_zero.2 hn)) 1

end TauCeti
