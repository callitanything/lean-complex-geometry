/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/BigOperators/Finset/BoundedOverlap.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Bounded overlap of families labelled by integers

Let the indices of a family be labelled injectively by integers. A finite set of indices whose
labels lie within `L` of a fixed integer has at most `2 L` elements; in particular, if `W i` is the
set of indices whose labels lie within `L` of that of `i`, then each `W i` has at most `2 L`
elements and each index lies in at most `2 L` of the sets `W i`. These are the counting hypotheses
of the banded Cauchy–Schwarz inequality `ENNReal.tsum_sum_mul_le_of_card_le`.

If the members of a family whose labels are at least `L` apart have zero product, then at most
`L` members are nonzero, so that the sum of squares of a real family is at most `L` when its values
lie in `[-1, 1]`; and if the family moreover sums to `1`, then `(∑_{k ∈ W} f k) f i = f i` for
every finite `W` containing the members whose labels lie within `L` of that of `i`, that is, the
neighbouring members sum to `1` wherever `f i ≠ 0`. Applied pointwise to a family of functions,
these give the finite overlap, the bounded sum of squares and the window identity of partitions of
unity such as the Littlewood–Paley cutoffs.

## Main results

* `TauCeti.card_le_two_mul_of_abs_sub_lt`: a set of indices with labels within `L` of `a` has at
  most `2 L` elements.
* `TauCeti.card_filter_mem_le_two_mul_of_abs_sub_lt`: if every `k ∈ W i` has label within `L` of
  that of `i`, then every index lies in at most `2 L` of the sets `W i`.
* `TauCeti.card_filter_ne_zero_le_of_mul_eq_zero`: at most `L` members of a family whose
  `L`-separated members have zero product are nonzero.
* `TauCeti.sum_sq_le_of_mul_eq_zero`: the sum of squares of such a real family with values in
  `[-1, 1]` is at most `L`.
* `TauCeti.sum_mul_eq_right_of_mul_eq_zero`: for such a real family summing to `1`,
  `(∑_{k ∈ W} f k) f i = f i` whenever `W` contains the indices with labels within `L` of that
  of `i`.
-/

public section

namespace TauCeti

variable {ι : Type*}

/-- **Neighbouring members of a partition of unity.** Let `f : ι → ℝ` satisfy `f i * f k = 0`
whenever the labels under `e : ι → ℤ` satisfy `e i + L ≤ e k`, and let `∑ₖ f k = 1` if
`f i ≠ 0`. Then `(∑_{k ∈ W} f k) f i = f i` for every finite set `W` containing the indices whose
labels lie within `L` of that of `i`. Applied to the values `ψ k ξ` of a family of functions, this
says the neighbouring members sum to `1` on the support of `ψ i`. -/
theorem sum_mul_eq_right_of_mul_eq_zero {f : ι → ℝ} {e : ι → ℤ} {L : ℕ}
    (hL : ∀ i k, e i + L ≤ e k → f i * f k = 0) {i : ι}
    (hsum : f i ≠ 0 → HasSum f 1) {W : Finset ι} (hW : ∀ k, |e k - e i| < L → k ∈ W) :
    (∑ k ∈ W, f k) * f i = f i := by
  rcases eq_or_ne (f i) 0 with h | h
  · rw [h, mul_zero]
  -- Multiply `∑ₖ f k = 1` by `f i`: the terms with `k ∉ W` vanish.
  have hzero : ∀ k ∉ W, f k * f i = 0 := fun k hk ↦ by
    have hk := mt (hW k) hk
    rw [abs_sub_lt_iff, not_and_or, not_lt, not_lt] at hk
    rcases hk with hk | hk
    · rw [mul_comm]
      exact hL i k (by omega)
    · exact hL k i (by omega)
  rw [Finset.sum_mul]
  exact (hasSum_sum_of_ne_finset_zero hzero).unique (by simpa using (hsum h).mul_right (f i))

end TauCeti
