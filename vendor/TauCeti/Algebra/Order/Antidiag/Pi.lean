/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Order/Antidiag/Pi.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Support, disjointness and size of function antidiagonals

`Finset.piAntidiag s n` is the finset of functions with support contained in `s` whose values sum
to `n` over `s`. Such a function therefore vanishes at every point outside `s`, and for a fixed `s`
the finsets `Finset.piAntidiag s n` are pairwise disjoint across sums `n`. For `s = univ` in a
finite type `ι` and `μ = ℕ`, the members of the antidiagonals of sums `< T` have every entry `< T`,
so there are at most `T ^ card ι` of them; this counts the Taylor coefficients of degree `< T` of a
function of `card ι` variables.

## Main results

* `Finset.piAntidiag_singleton_eq`: the compositions of `n` supported on a singleton `{i}` are
  the single function with value `n` at `i`.
* `Finset.eq_zero_of_notMem_of_mem_piAntidiag`: a member of `Finset.piAntidiag s n` vanishes off
  `s`.
* `Finset.pairwiseDisjoint_piAntidiag`, `Finset.sum_biUnion_piAntidiag`: the function antidiagonals
  over `s` are pairwise disjoint across target sums, so a sum over a union of antidiagonals is taken
  value by value.
* `Finset.sum_le_of_mem_biUnion_piAntidiag`: the members of the antidiagonals of sums `≤ T` over
  `s` have sum `≤ T` over `s`.
* `Finset.card_biUnion_range_piAntidiag_le`: there are at most `T ^ card ι` multi-indices
  `α : ι → ℕ` of total degree `< T`.
* `Finset.sigmaPiAntidiagUnivEquiv`: the disjoint union of the antidiagonals
  `Finset.piAntidiag univ n` over all `n` is the type of all functions `ι → μ`, so a series over
  multi-indices can be grouped by total degree.
-/

public section

namespace Finset

variable {ι μ : Type*} [DecidableEq ι] [AddCommMonoid μ] [HasAntidiagonal μ] [DecidableEq μ]
  {s : Finset ι} {n : μ} {f : ι → μ} {i : ι}

/-- The function antidiagonals `Finset.piAntidiag s n` are pairwise disjoint across sums `n`. -/
theorem pairwiseDisjoint_piAntidiag (s : Finset ι) (t : Set μ) :
    t.PairwiseDisjoint (piAntidiag s) :=
  fun _ _ _ _ hmn ↦ disjoint_left.2 fun _ hm hn ↦
    hmn ((mem_piAntidiag.1 hm).1.symm.trans (mem_piAntidiag.1 hn).1)

/-- A product over a union of function antidiagonals is taken antidiagonal by antidiagonal. -/
@[to_additive /-- A sum over a union of function antidiagonals is taken antidiagonal by
antidiagonal. -/]
theorem prod_biUnion_piAntidiag {M : Type*} [CommMonoid M] [DecidableEq (ι → μ)] (s : Finset ι)
    (t : Finset μ) (g : (ι → μ) → M) :
    ∏ f ∈ t.biUnion (piAntidiag s), g f = ∏ k ∈ t, ∏ f ∈ piAntidiag s k, g f :=
  prod_biUnion (pairwiseDisjoint_piAntidiag s (t : Set μ))

/-- A function `α : ι → ℕ` in one of the antidiagonals `piAntidiag s k`, `k ≤ T`, has sum
`∑ i ∈ s, α i ≤ T`. -/
theorem sum_le_of_mem_biUnion_piAntidiag [DecidableEq (ι → ℕ)] {T : ℕ} {α : ι → ℕ}
    (hα : α ∈ (range (T + 1)).biUnion (piAntidiag s)) : ∑ i ∈ s, α i ≤ T := by
  obtain ⟨k, hk, hαk⟩ := mem_biUnion.1 hα
  exact (mem_piAntidiag.1 hαk).1.trans_le (Nat.lt_succ_iff.1 (mem_range.1 hk))

end Finset
