/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/BigOperators/Fin.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn
import TauCeti.Data.Fin.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Finset.NoncommProd
import TauCeti.Algebra.GroupWithZero.Indicator

/-!
# Sums and products over `Fin n`

A finite power sum splits into its constant term and its tail multiplied by the variable
(`Fin.sum_univ_mul_pow_succ`).

Successive differences along a finite sequence sum to the difference of its endpoints,
including the empty edge sequence. Reversing every difference reverses the endpoint difference.
Around a cycle, where the successor of the last index is the first one, the increments
`f (finRotate n i) - f i` sum to zero (`Fin.sum_univ_finRotate_sub`, multiplicatively
`Fin.prod_univ_finRotate_div`).
Read backwards, a sum over `Fin (n + 1)` is the sum over `Finset.range (n + 1)` of the values at
`n - i` (`Fin.sum_univ_eq_sum_range_sub`, multiplicatively `Fin.prod_univ_eq_prod_range_sub`).
The alternating sum over the faces of a simplex of the products of values on its front and back
faces splits as in the Leibniz rule for cup products (`Fin.sum_neg_one_pow_zsmul_mul_succAbove`).
Summing a tuple on `Fin (k + 1)` with one index left out, over all choices of the omitted
index, counts every entry `k` times (`Fin.sum_sum_succAbove`, multiplicatively
`Fin.prod_prod_succAbove`).
A product over the increasing pairs `i < j` of `Fin n` of a function of the underlying natural
numbers is a product over `i ∈ range n` and `j ∈ Ico (i + 1) n`
(`Fin.prod_prod_Ioi_eq_prod_range_prod_Ico`, additively `Fin.sum_sum_Ioi_eq_sum_range_sum_Ico`).
The sum `∑ₗ D l ∏_{l' ≠ l} A l'`, which replaces one entry of a product at a time, splits off its
first index (`Fin.sum_mul_prod_erase_succ`).
A product over `Fin (n + 2)` splits off its first two, its last two, or its first and last indices
(`Fin.prod_univ_succ_succ`, `Fin.prod_univ_castSucc_castSucc`, `Fin.prod_univ_castSucc_succ`).
The equivalence omitting the last index also reindexes sums by the preceding indices, and a
filtered product over `Fin (n + 1)` splits off its first index; when two such products agree and
so do their first factors, the products over the remaining indices agree. In particular a
product over the indices below `k.succ` splits off its first index (`Fin.prod_Iio_succ`).
A product over `Fin i` through `Fin.castLE` is the product over the indices below `i : Fin n`
(`Fin.prod_castLE_eq_prod_Iio`, additively `Fin.sum_castLE_eq_sum_Iio`).

A product (or sum) over all subsets `s : Finset (Fin n)` splits into `∅` and nonempty subsets
grouped by their maximum element `j : Fin n` (`Fin.prod_univ_finset_eq_mul_prod_insert_max`,
`Fin.sum_univ_finset_eq_add_sum_insert_max`). Inserting a maximum cut `j : Fin n` above
`t : Finset (Fin j.val)` preserves the first `t.card + 1` cut-set block sizes and appends a last
block of size `n - j.val`, splitting the product (or sum) of any function of block sizes
(`Fin.prod_card_filter_castSucc_lt_insert_max`, `Fin.sum_card_filter_castSucc_lt_insert_max`).

Along a divisibility chain `d₀ ∣ d₁ ∣ ⋯`, the product of the first `k` entries divides the
product of the entries at any `k` distinct positions. This is what makes the leading `k × k`
minors of a diagonal matrix with chained entries the smallest ones in divisibility.

A tuple is determined by its leading partial sums `∑_{j < k} a j`, and in a canonically ordered
monoid each of them is at most the total. These are the facts about the dominance order of
exponent vectors (compare leading partial sums) that triangular expansions in Hecke rings use.

A product over the pairs `Fin 2 → α` is the double product over their two entries, and a
product over the triples `Fin 3 → α` is the triple product over their three entries. More
generally, a product over the tuples on `Fin (n + 1)` splits off their first entry
(`Fintype.prod_piFinSucc`). A product
(or sum) over `Fin R × Fin S` with reversed second coordinate `S - 1 - j` reindexes as a double
product (or sum) over `Finset.range R` and `Finset.range S` (`Fintype.prod_fin_prod_rev`,
`Fintype.sum_fin_prod_rev`). A double sum over pairs of paths `Fin (i + 1) → X` and
`Fin (j + 1) → X` meeting at an endpoint is a sum over the paths of length `i + j`
(`Fin.sum_sum_ite_apply_last_eq_apply_zero`). A sum over the pairs `(a, b)` with `P a` and a fixed
second entry `b` is the sum over the `a` with `P a`. Appending zero columns to the rows of a
nonempty family leaves the sum of the products of its columns unchanged
(`Fin.sum_prod_append_zero`).

Deleting the entry at position `p` of a tuple leaves its partial products up to `p` unchanged
(`Fin.partialProd_removeNth_of_le`); in a group, the later partial products of the shortened tuple
are those of the original one with the factor at `p` cancelled
(`Fin.partialProd_removeNth_of_ge`).

A strictly increasing list `a` on `Fin (n + 1)` in an additive group with a preorder (no
compatibility between the two is needed) telescopes (`StrictMono.eq_add_sum_ite_sub`): `a k` is
`a 0` plus the gaps below `a k`, and a finset sum of values in the list is the cardinality times
`a 0` plus, for each gap, the number of elements above its lower threshold times the gap
(`StrictMono.sum_eq_card_nsmul_add_sum_card_filter_nsmul_sub`).

Mathlib's `finSigmaFinEquiv` places the pair `⟨i, k⟩`, `k < m i`, at `∑_{i' < i} m i' + k`
(`val_finSigmaFinEquiv_eq_sum_filter`), so pairs with an earlier first entry come earlier
(`finSigmaFinEquiv_lt_of_fst_lt`). Read as the positions of `r` consecutive blocks of lengths
`m i`, the cyclic successor `finRotate` moves inside a block to the next position of that block
(`Fin.finRotate_finSigmaFinEquiv_of_lt`), and from the last position of a block to the first
position of the cyclically next block, when that block is nonempty
(`Fin.finRotate_finSigmaFinEquiv_of_eq`). The list of values of a function on `Fin (∑ i, m i)`
is the concatenation of the lists of its values on the blocks (`List.ofFn_sum`), as `List.ofFn_mul`
says for blocks of equal length.
For a multi-index `α : Fin n → ℕ`, the blocks of lengths `αᵢ` give the word
`TauCeti.multiIndexWord α` listing each index `i` exactly `αᵢ` times, in increasing order
(`TauCeti.card_filter_multiIndexWord_eq`); a product over its letters is the monomial
`∏ᵢ gᵢ ^ αᵢ` (`TauCeti.prod_multiIndexWord`), and a sum over its letters is `∑ᵢ αᵢ • gᵢ`
(`TauCeti.sum_multiIndexWord`).

The tuples `ω : ∀ i : Fin (n + 1), α i` with `P ω` are counted by their first entry
(`Fin.card_filter_eq_sum_card_filter_cons`).
-/

public section

namespace Fin

end Fin

namespace Fintype

end Fintype

namespace Fin

open TauCeti

variable {r : ℕ} {m : Fin r → ℕ}

end Fin

namespace List

end List

namespace TauCeti

/-- The word in the indices `Fin n` listing each index `i` exactly `αᵢ` times, in increasing
order. Evaluating an iterated derivative on the directions of this word computes the monomial
`∂^α` in directional derivatives. -/
def multiIndexWord {n : ℕ} (α : Fin n → ℕ) (j : Fin (∑ i, α i)) : Fin n :=
  (finSigmaFinEquiv.symm j).1

/-- The letter of `TauCeti.multiIndexWord α` at a position in the block of `i` is `i`. -/
@[simp]
theorem multiIndexWord_finSigmaFinEquiv {n : ℕ} (α : Fin n → ℕ) (p : (i : Fin n) × Fin (α i)) :
    multiIndexWord α (finSigmaFinEquiv p) = p.1 := by
  simp [multiIndexWord]

open Finset in
/-- Each index `i` occurs exactly `αᵢ` times in `TauCeti.multiIndexWord α`. -/
@[simp]
theorem card_filter_multiIndexWord_eq {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    #{j | multiIndexWord α j = i} = α i := by
  rw [card_filter, ← Fintype.sum_equiv finSigmaFinEquiv (fun p ↦ if p.1 = i then 1 else 0)
    (fun j ↦ if multiIndexWord α j = i then 1 else 0) fun p ↦ by simp,
    Fintype.sum_sigma]
  simp [apply_ite]

/-- A product over the letters of `TauCeti.multiIndexWord α` is the monomial `∏ᵢ gᵢ ^ αᵢ`. -/
@[to_additive (attr := simp) /-- A sum over the letters of `TauCeti.multiIndexWord α` is
`∑ᵢ αᵢ • gᵢ`. -/]
theorem prod_multiIndexWord {n : ℕ} {M : Type*} [CommMonoid M] (α : Fin n → ℕ) (g : Fin n → M) :
    ∏ j, g (multiIndexWord α j) = ∏ i, g i ^ α i := by
  rw [← Fintype.prod_equiv finSigmaFinEquiv (fun p ↦ g p.1) _ fun p ↦ by simp]
  simp [Fintype.prod_sigma]

end TauCeti

namespace StrictMono

end StrictMono

namespace Fin

end Fin

namespace Fin

end Fin
