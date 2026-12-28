/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Data/Set/Card.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Set.Card
import TauCeti.Data.Set.Function
import TauCeti.Data.Set.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Nat

/-!
# Cardinalities of images, complements, coverings, preimages, fibres, products and doubled sets

Two maps on a common index type that identify the same pairs of indices of a set `I` take equally
many values on `I` (`Set.encard_image_eq_encard_image_of_eq_iff`): both images are injective
projections of the image of `I` under the pair of maps.

For `n > 0`, every natural number `j` is the quotient `i / n` of exactly the `n` natural numbers
`n * j, …, n * j + n - 1`. Hence for `n > 0` the preimage of a finite set `S ⊆ ℕ` under
`i ↦ i / n` has `n` times as many elements as `S`. This is the counting fact behind sequences that
repeat each term `n` times, such as the singular values of a block sum of `n` copies of one map.

The range of a family has at most as many elements as its index type (`Set.encard_range_le`).

Adding a fresh element to a set removes one element from its complement
(`Set.encard_compl_insert_add_one`), and removing two distinct elements of a finite set lowers its
`Set.ncard` by two (`Set.ncard_sdiff_pair_add_two`). A set of naturals containing `0` has one more
element, in `ℕ∞`, than the set of indices whose successor lies in it
(`Set.encard_preimage_succ_add_one`).

The points of the range of a map `φ` into a sigma type that lie in the fibre over `i` are counted
by the arguments that `φ` maps into that fibre, provided `φ` is injective on those arguments
(`Set.ncard_preimage_sigmaMk_range`),
and the fibre of `Sigma.fst` over `x` has `encard` equal to `ENat.card (Y x)`
(`Set.encard_setOf_sigma_fst_eq`). For a map injective on `s`, the fibre of `s` over `y` has
one element when `y` is a value of the map on `s` and none otherwise
(`Set.InjOn.encard_inter_preimage_singleton`).

A property read off the same function on both copies of `ι` in `ι ⊕ ι` holds on twice as many
indices as on `ι` (`Set.ncard_setOf_sumElim`). A property of the first coordinate of `α × β` holds
on `Nat.card β` times as many pairs as elements of `α` (`Set.ncard_setOf_fst`). In preimage form,
the preimage of `s : Set α` under `Prod.fst` has `Nat.card β * s.ncard` elements
(`Set.ncard_preimage_fst`).

Reading a set of indices of `Fin (n + 1)` through `k.succAbove` counts its elements other than
`k` (`Set.ncard_preimage_succAbove`).

For an injective map `f` from a finite type into a linear order, the number of indices whose value
lies below `f a` determines `a` (`Set.injective_ncard_setOf_lt`): it is the rank of `f a` among
the values of `f`. Each `j < Nat.card ι` is the rank of exactly one index
(`Set.encard_setOf_ncard_setOf_lt_eq`). For a strictly monotone map on `Fin n`, the rank of `f k`
is `k` (`Set.ncard_setOf_lt_of_strictMono`). The elements of `Fin n` whose value satisfies a
predicate on `ℕ` are counted by the natural numbers below `n` that satisfy it
(`Fin.ncard_setOf_val`), a count that `decide` can evaluate on `Finset.range n`.

The same count works for a set `s`, provided only finitely many of its points lie below each one.
For `f` injective on `s`, the number of points of `s` below `f a` determines `a ∈ s`
(`Set.InjOn.injOn_ncard_sep_lt`), and every natural number `n` strictly below `s.encard` is such
a count (`Set.exists_mem_ncard_sep_lt_eq`). When `s` is partitioned into a finite prefix `a` and
a strictly increasing tail `z : ℕ → ι` above `a`, the rank of `z n` is `a.ncard + n`
(`Set.ncard_sep_lt_eq_ncard_add`). This lists `s` in increasing order of `f`, as a sequence
indexed by `ℕ`, such as the zeros of an analytic function ordered by modulus.

A set covered by finitely many finite sets `C i` is finite, with at most `∑ i, |C i|` elements
(`Set.finite_and_ncard_le_sum_of_subset_biUnion`). Over a finite index type, the triples
`(i, a, b)` with `a ∈ A i` and `b ∈ B i` are counted fibrewise by `∑ i, |A i| * |B i|`
(`Set.ncard_setOf_and_and_mem_and_mem`); this is the count behind the coefficients of a composite
of two counting matrices. Cast into a semiring, the count is `∑ i, a i * b i` for coefficients
`a i` equal to `|A i|` when `P i` holds and `0` otherwise, and `b i` likewise for `B i` and `Q i`
(`Set.natCast_ncard_setOf_and_and_mem_and_mem`). The same fibrewise regrouping sums weights
`g i y * k i z` over the triples into `∑ i, a i * b i`, for `a i` the sum of `g i` over `A i` when
`P i` holds and `0` otherwise, and `b i` likewise (`Set.finsum_mem_setOf_and_and_mem_and_mem`);
this is the coefficient of a composite of two matrices whose entries are weighted counts, such as
signed counts.
A sum of signs `±1` over a finite set, read in a ring of characteristic two, is the number of
elements of the set (`Set.intCast_finsum_mem_eq_ncard_of_eq_one_or_eq_neg_one`): modulo two, a
signed count is a count. Over `ℤ` it is the number of signs `1` minus the number of signs `-1`
(`Set.finsum_mem_eq_ncard_sub_ncard`). The points of a set whose image is the image of another set
are counted along that correspondence (`Set.ncard_sep_eq`), and those of a set whose image is split
into the images of two sets along that splitting (`Set.ncard_sep_eq_add`).

A set of naturals with at most `n` elements up to `2n`, for arbitrarily large `n`, leaves at least
`n + 1` numbers up to `2n` outside it for each such `n`, so its complement is infinite
(`Set.infinite_compl_of_ncard_inter_Iic_le`). Constructions of simple sets obtain
coinfiniteness from this counting invariant.

The statement `Set.ncard_preimage_div` needs no hypotheses: `Set.ncard` is `0` on infinite sets,
and `i / 0 = 0` makes the preimage under division by zero either `∅` or all of `ℕ`, so both
sides are `0` when `S` is infinite or `n = 0`.

A map whose fibres are the pairs `{x, σ x}`, for a map `σ` without fixed points, doubles
cardinalities: the preimage of a set `B` in its range has twice as many elements as `B`
(`Set.ncard_preimage_eq_two_mul_ncard`). The quotient of a group by a central subgroup of order
two is such a map.

The natural numbers strictly below `m : ℕ∞` have extended cardinality `m`
(`Set.encard_setOf_natCast_lt`).

The fibre of the first pullback projection has the same `Set.ncard` as the original fibre
(`Function.Pullback.ncard_preimage_fst_singleton`). An equivalence onto the preimage of a subset
transfers `Set.ncard` of fibres over that subset (`Equiv.ncard_fiber_eq_of_preimage`). These
identities transfer sheet counts from local models; `Set.ncard` is zero on infinite fibres.

For finite sets, equality and inequality of `Set.encard` are equivalent to equality and
inequality of `Set.ncard` (`Set.encard_eq_encard_iff_ncard_eq_ncard`,
`Set.encard_le_encard_iff_ncard_le_ncard`).

A set of lists built from an optional empty list `[]` and disjoint `List.cons a` images over a
finite set `T` has cardinality `(if P then 1 else 0) + ∑ a ∈ hT.toFinset, (S a).ncard`
(`Set.ncard_nil_union_biUnion_cons`).

The preimage of a finite set `S` with finite fibres is counted fibrewise as
`∑ y ∈ hS.toFinset, (f ⁻¹' {y}).ncard` (`Set.ncard_preimage_eq_sum_ncard_preimage_singleton`).

The `Set.encard` of a union of pairwise disjoint sets indexed by a finset is the sum of their
`Set.encard`s (`Finset.set_encard_biUnion`), the equality case of Mathlib's
`Finset.set_encard_biUnion_le`. Applied to the partition of a type into the fibres of a map to a
finite type, it counts the type fibrewise in `ℕ∞` (`ENat.card_eq_sum_encard_fiberwise`), the
extended analogue of Mathlib's `Finset.card_eq_sum_card_fiberwise`; this needs no finiteness of
the source, since both sides are `⊤` when it is infinite. The degree sum of a graph is of this
form: the darts of a graph are partitioned by their sources, and the marks of a marked curve by the
components carrying them.

When each of finitely many sets `T a` lies in a finset `s` and has `k` elements, the pairs of an
element `b ∈ s` and an index `a` with `b ∉ T a` number `(#s - k) * Nat.card α`
(`Finset.sum_natCard_notMem_of_subset`): each index misses exactly `#s - k` elements of `s`. For
sets in a finite type `β` this gives `(card β - k)` times the number of indices
(`Set.sum_natCard_notMem`). Kelly's lemma on graph reconstruction counts copies of a graph that
avoid a vertex this way, and its edge version counts copies that avoid an edge.

A union of at most `a` sets indexed by a finset, each with at most `b` elements, has at most
`a * b` elements (`Finset.set_encard_biUnion_le_mul`).

For a list of pairwise disjoint finite sets, the `Set.ncard` of the union is the sum of the
`Set.ncard`s of the sets (`List.set_ncard_biUnion`).
-/

public section

namespace Set

end Set

/-- The fibre of `Function.Pullback.fst` over `a` has the same `Set.ncard` as the fibre of `q`
over `f a`. Both sides are zero for infinite fibres. -/
@[simp]
theorem Function.Pullback.ncard_preimage_fst_singleton {A B C : Type*}
    {f : A → B} {q : C → B} (a : A) :
    ((Function.Pullback.fst : f.Pullback q → A) ⁻¹' {a}).ncard =
      (q ⁻¹' {f a}).ncard :=
  Set.ncard_congr' (Function.Pullback.fstPreimageEquiv a)

namespace Finset

end Finset

namespace List

end List
