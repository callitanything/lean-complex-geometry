/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/BigOperators/Finset/Range.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Range reindexing for finite sums

Generic identities for sums indexed by `Finset.range` and `Finset.Ioo`. These are used by
coderivation/Taylor expansions, which reindex a cut-and-collapse double sum over a triangle to a
square and enlarge a vanishing-off-the-block range, and by divided-power exponential calculations,
which reindex a sum over antidiagonals to a rectangle. The same reindexing multiplies sums
`∑_{i < k} eⁱ uᵢ` in a parameter with `eᵏ = 0` like truncated power series, as needed for
`e`-adic expansions. Reindexing a sum over a finite subset of a
linear order by the rank of each element turns the recurrences of Catalan-type enumerations, such
as those of noncrossing partitions, into sums over `Finset.range`. Iterating a first-order
recurrence `aₖ t(k + 1) = bₖ t(k)` over `range m` relates `t(n + m)` to `t(n)` through the
products of the coefficients, as for Catalan numbers and hypergeometric terms.

## Main results

* `Finset.sum_range_sq_sub_eq`: the telescoping-square identity for successive differences.
* `TauCeti.map_prod_iterate_div`, `TauCeti.map_sum_iterate_sub`: telescope the product or sum
  of the first `n` iterates of an endomorphism.
* `TauCeti.prod_range_iterate_div_eq_one_of_iterate_eq`,
  `TauCeti.sum_range_iterate_sub_eq_zero_of_iterate_eq`: the orbit product of `x / f x` (or sum of
  `x - f x`) over `range n` is trivial when `f^[n] x = x`.
* `Finset.prod_range_ite_even`, `Finset.sum_range_ite_even`: keeping only the even-indexed factors
  among the first `N` gives the first `(N + 1) / 2` values `g k` at the halved indices.
* `Finset.prod_range_succ_eq_prod_two_mul`, `Finset.sum_range_succ_eq_sum_two_mul`: a product
  over `range (n + 1)` whose odd-index factors are trivial is the product of the factors at the
  even indices `2k`, `k ≤ n / 2`.
* `sum_Ioo_eq_sum_range`: a sum over `Ioo 0 n` equals the sum over `range n` when the summand at
  `0` vanishes.
* `Finset.sum_range_min_diag_flip`: reindex a three-variable truncated triangle as a slice of
  a cube.
* `Finset.sum_sigma_min_smul_eq_sum_filter_product`: the same reindexing for a sum weighted by
  `t ^ m * u ^ n`, which becomes the weight `u ^ p * (t * u) ^ k * t ^ q`.
* `Finset.sum_smul_mul_sum_smul_of_mul_eq_sum`: turn coefficient-one normal ordering into a
  factorization of finite generating sums.
* `sum_range_triangle`: summing over pairs `(c, p - c)` with `c ≤ p < K` equals the square
  `range K × range K` when the family vanishes off the triangle.
* `Finset.sum_range_sum_range_tsub_eq_sum_ite`: the two orderings of a sum over the triples
  `k + i + j = r`, as in the collection of the terms of a product of two expansions with a third
  index.
* `Finset.sum_range_succ_sum_range_succ_comm`: exchange the order of a double sum over the
  triangle `k ≤ s ≤ n`, writing the outer index as `s = k + j`.
* `Finset.sum_range_succ_sum_range_succ_sum_range_succ_sum_range_succ_comm`: the same exchange in
  two pairs of indices at once.
* `sum_range_add_antidiagonal_of_support`: a sum over antidiagonals below `k + l` equals
  the rectangle `range k × range l` when the summand vanishes outside that rectangle.
* `sum_range_triangle_two_mul_add_one`: summing over pairs `(c, p - c)` with `c ≤ p ≤ 2 K`
  equals the square `range K × range K` when the family vanishes off that square.
* `sum_range_pow_mul_mul_sum_range_pow_mul_of_pow_eq_zero`: the product of two sums truncated
  at a vanishing power `eᵏ = 0` is the truncation of their Cauchy product.
* `sum_sum_range_eq_of_eq_zero_right`: enlarging both ranges of a double sum that vanishes outside
  a rectangle.
* `sum_range_ite_pair_of_eq_add_one`, `sum_range_ite_pair_of_eq`,
  `sum_range_ite_pair_of_lt`: evaluate an alternating-pair sum at either partner or below all pairs.
* `sum_range_eq_of_eq_zero_off_pair` and `sum_range_eq_of_eq_zero_off_triple`: convenient
  specializations to supports of size two and three.
* `sum_range_add_add`: splitting a `range n` sum into a prefix, a block, and a suffix.
* `sum_sum_range_split_blocks`: splitting a double sum over the blocks of a word at one position
  into the blocks containing it, those before it, and those after it.
* `sum_range_min_add_two`: the two-step recurrence satisfied by the sums
  `∑_{i ≤ min j r} c^i a (j + r − 2i)`.
* `sum_range_min_zero`: the base case `j = 0` of that recurrence, which its `j + 1` cannot state.
* `two_mul_sum_range_pair`: twice the sum of the products over the pairs `i < j < k` is the
  square of the sum minus the sum of the squares.
* `sum_range_succ_smul_pow_sub`, `sum_range_succ_smul_pow_sub'`: the Horner recursion
  `V (m + 1) = c (m + 1) • 1 + a * V m = c (m + 1) • 1 + V m * a` for the convolutions
  `V m = ∑ k ∈ range (m + 1), c k • a ^ (m - k)` of scalars with the powers of `a`.
* `Finset.sum_range_succ_eq_sum_range_add`: regroup a sum whose successive terms split into
  adjacent contributions, retaining the final boundary term.
* `Finset.prod_range_two_mul`, `Finset.sum_range_two_mul`: split a product or sum over
  `range (2 * k)` into its even and odd indices.
* `Finset.prod_range_two_mul_add_one`, `Finset.sum_range_two_mul_add_one`: split a product or sum
  over `range (2 * k + 1)` into its even and odd indices.
* `Finset.prod_range_add_sub_eq`, `Finset.sum_range_add_sub_eq`: reverse the order of `k`
  consecutive factors or terms, `∏_{i<k} f(a+k-i) = ∏_{i<k} f(a+i+1)`.
* `Finset.prod_range_two_mul_add_one_eq_prod_mul_mul`,
  `Finset.sum_range_two_mul_add_one_eq_sum_add_add`: split a product or sum over `range (2 * k + 1)`
  into the pairs of indices `i` and `2 * k - i` with `i < k`, and the middle index `k`.
* `Finset.prod_range_ite_lt`, `Finset.sum_range_ite_lt`: a product or sum over `range n` whose
  factors past `x ≤ n` are replaced by `1` or `0` is the product or sum over `range x`.
* `Finset.prod_range_ite_add_eq`, `Finset.sum_range_ite_add_eq`: a product or sum over `r ≤ n`
  supported on `r + d = k` is the factor or term at `r = k - d`, if those beyond `n` are trivial.
* `Finset.prod_range_eq_mul_prod_range_succ`, `Finset.sum_range_eq_add_sum_range_succ`: shift
  the index of a product or sum over `range n` whose factor or term at the top index `n` is
  trivial.
* `Finset.prod_range_eq_prod_mul_prod_sub`, `Finset.sum_range_eq_sum_add_sum_sub`: split a
  product or sum over `range n` at `k ≤ n` into a prefix over `range k` and a shifted tail over
  `range (n - k)`.
* `Finset.four_dvd_sum_range_two_mul_add_one`: a sum over `range (2 * k + 1)` of even terms,
  symmetric under `i ↦ 2 * k - i` and vanishing at the middle index `k`, is divisible by `4`.
* `Finset.prod_card_filter_lt_card_filter_gt`, `Finset.sum_card_filter_lt_card_filter_gt`: reindex
  a product or sum over a finite subset `s` of a linear order by the number of elements of `s`
  before each element.
* `Finset.prod_range_mul_eq_prod_prod`, `Finset.sum_range_mul_eq_sum_sum`: split a product or
  sum over `range (n * q)` into `q` consecutive blocks of `n` terms.
* `Finset.sum_range_two_mul_succ`: the sum `∑_{i=1}^{m} 2i` of the first `m` positive even
  numbers is `m (m + 1)`.
* `Finset.sum_range_add_two_mul`: the sum `∑_{j<J} (D + 2j + 1)` of an arithmetic progression
  with common difference `2` is `J (D + J)`.
* `Finset.sum_range_min_add_one_sub_two_mul`: the Clebsch–Gordan dimension count
  `∑_{k ≤ min m n} (m + n - 2k + 1) = (m + 1)(n + 1)`.
* `TauCeti.prod_range_mul_eq_prod_range_mul`: iterating a first-order recurrence
  `aₖ t(k + 1) = bₖ t(k)` from `n` to `n + m`.
* `Finset.sum_range_sum_range_split_gap`: split a double sum over `range n × range n` by the gap
  `N` between the indices into the pairs with `k < l - N`, those with `l < k - N` and those with
  `|k - l| ≤ N`, as in Bony's decomposition of a product of two Littlewood–Paley partial sums.
-/

public section

namespace Finset

end Finset

namespace TauCeti

open Finset

/-- Summing a two-variable family over the pairs `(c, p - c)` with `c ≤ p < K` is the same as
summing it over the square `range K × range K`, when the family vanishes off the triangle. -/
theorem sum_range_triangle {N : Type*} [AddCommMonoid N] (K : ℕ) (g : ℕ → ℕ → N)
    (hg : ∀ c q : ℕ, K ≤ c + q → g c q = 0) :
    ∑ p ∈ range K, ∑ c ∈ range (p + 1), g c (p - c) =
      ∑ c ∈ range K, ∑ q ∈ range K, g c q := by
  rw [sum_range_diag_flip]
  refine sum_congr rfl fun c hc ↦ ?_
  simp only [mem_range] at hc
  exact sum_subset (range_subset_range.mpr (Nat.sub_le K c)) fun q _ hq ↦ by
    simp only [mem_range, not_lt] at hq
    exact hg c q (by omega)

/-- A sum over all antidiagonals below `k + l` equals the sum over the rectangle
`range k × range l`, provided the summand vanishes whenever the first coordinate is at least
`k` or the second coordinate is at least `l`. -/
theorem sum_range_add_antidiagonal_of_support
    {N : Type*} [AddCommMonoid N] (k l : ℕ) (f : ℕ × ℕ → N)
    (hf : ∀ i j, k ≤ i ∨ l ≤ j → f (i, j) = 0) :
    ∑ n ∈ range (k + l), ∑ ij ∈ antidiagonal n, f ij =
      ∑ i ∈ range k, ∑ j ∈ range l, f (i, j) := by
  simp_rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_triangle (k + l) (fun c q ↦ f (c, q)) fun c q h ↦ hf c q (by omega)]
  rw [← sum_subset (range_subset_range.2 (Nat.le_add_right k l)) fun i _ hi ↦
    sum_eq_zero fun j _ ↦ hf i j (.inl (by simpa using hi))]
  exact sum_congr rfl fun i _ ↦ (sum_subset (range_subset_range.2 (Nat.le_add_left l k))
    fun j _ hj ↦ hf i j (.inr (by simpa using hj))).symm

/-! ### The two-step recurrence of the sums `∑_{i ≤ min j r} c^i a (j + r − 2i)` -/

end TauCeti

namespace Finset

/-- **Reordering a sum over the triples `k + i + j = r`.** Summing over `k ≤ r` and `i ≤ r - k`,
with `j = r - k - i`, gives the same as summing over the pairs `i + j ≤ r`, with
`k = r - (i + j)`. -/
theorem sum_range_sum_range_tsub_eq_sum_ite {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → ℕ → M)
    (r : ℕ) :
    ∑ k ∈ range (r + 1), ∑ i ∈ range (r - k + 1), F k i (r - k - i) =
      ∑ i ∈ range (r + 1), ∑ j ∈ range (r + 1),
        if i + j ≤ r then F (r - (i + j)) i j else 0 := by
  rw [← TauCeti.sum_range_triangle (r + 1) _ fun _ _ h ↦ ite_eq_right (by omega),
    ← sum_flip (fun k ↦ ∑ i ∈ range (r - k + 1), F k i (r - k - i))]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [Nat.sub_sub_self (mem_range_succ_iff.1 hp)]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [mem_range] at hp hi
  rw [ite_eq_left (by omega), Nat.add_sub_cancel' (by omega)]

end Finset
