/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arend Mellendijk, OpenAI Codex
-/
-- Modified copy of TauCeti/Data/Nat/Interval.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Count
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt

/-!
# Counting in natural intervals

The exact number of multiples of `d` in `(a, b]` is `b / d - a / d` (`Nat.Ioc_filter_dvd_card`),
and for `[a, b)` it is `b / d + 1` on `[0, b + 1)` (`Nat.Ico_zero_add_one_filter_dvd_card`) and
`(b - 1) / d - a / d` on `[a + 1, b)` (`Nat.Ico_add_one_left_filter_dvd_card`). The quotient
difference `b / d - a / d` lies between `(b - a) / d` and `(b - a) / d + 1`
(`Nat.sub_div_le_div_sub_div`, `Nat.div_sub_div_le_sub_div_add_one`), and the same bounds hold for
multiples of `d` in `[a, b)` (`Nat.sub_div_le_Ico_filter_dvd_card`,
`Nat.Ico_filter_dvd_card_le_sub_div_add_one`).
This supplies the exact local counts for interval sieves. Complementing Mathlib's
`Nat.Ioc_filter_dvd_card_eq_div`, the non-multiples of `d` in `(0, n]` combine with `n / d` to
give `n`, and those in `[1, n)` combine with `(n - 1) / d` to give `n - 1`. A sum over the
multiples of `p` in `[1, K]` is the sum over `p * k` for `k ∈ [1, K / p]`.
The counting argument is adapted from [Arend Mellendijk, PNT+, BrunTitchmarsh.lean]
(https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/7c7892801a0937aa6925e531a5e2c105bd20690b/PrimeNumberTheoremAnd/BrunTitchmarsh.lean).

For a decidable predicate `p`, the number of `n` in a half-open interval `[l, u)` satisfying `p`
is the difference `Nat.count p u - Nat.count p l` of two initial counts
(`Nat.card_filter_Ico_eq_count_sub`); for a closed interval `[l, u]` it is
`Nat.count p (u + 1) - Nat.count p l` (`Nat.card_filter_Icc_eq_count_sub`). In particular there
are `⌊n/2⌋` odd numbers below `n` (`Nat.card_filter_odd_range`).

The squares in `[1, N]` are the `m²` for `m ∈ [1, ⌊√N⌋]`, so a sum over them is a sum over `m`
(`Nat.sum_Icc_filter_isSquare_eq`) and there are `Nat.sqrt N` of them
(`Nat.card_Icc_filter_isSquare`).

A window `[lo, a + b)` whose lower end `lo` is at least the truncated difference `a - b` has at
most `2 * b` elements. This covers both `[a - b, a + b)`, the `k` with `a ≤ k + b` and
`k < a + b`, and `[a + 1 - b, a + b)`, the `k` with `a < k + b` and `k < a + b`. Dyadic
decompositions sum over such windows of neighbouring scales.
-/

public section

namespace Nat

/-- A window `[lo, a + b)` whose lower end `lo` is at least the truncated difference `a - b` has
at most `2 * b` elements. The bound is attained by `[a - b, a + b)` when `b ≤ a`. -/
theorem card_Ico_add_le_two_mul_of_sub_le (a b : ℕ) {lo : ℕ} (h : a - b ≤ lo) :
    (Finset.Ico lo (a + b)).card ≤ 2 * b := by
  rw [card_Ico]
  omega

end Nat
