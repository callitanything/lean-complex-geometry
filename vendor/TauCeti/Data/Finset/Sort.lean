/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Data/Finset/Sort.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Rotate
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Chain
import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.List.Zip

/-!
# Sorting finsets

Sorting the finset `{a, b}` of two distinct elements with `r a b` gives the list `[a, b]`, and
sorting `s.erase a` gives the sorted list of `s` with `a` erased.

For a map `f` that is monotone on a finset `s` of a linear order, the points of `s` sorted in
increasing order are the concatenation, over the values `y` of `f` on `s` in increasing order, of
the sorted fibres `{x ∈ s | f x = y}`. Consequently the ordered product of a word along `s` is the
ordered product, over the values of `f` on `s`, of the ordered products along the fibres.

Consecutive entries of the sorted list of `s` are the pairs of positions of `s` with no position of
`s` strictly between them, so a chain condition on the sorted list is a condition on such adjacent
pairs.

The `m`-th element of a finset `s` in increasing order, `s.orderEmbOfFin h m`, has exactly `m`
elements of `s` below it.

For a finset `s` of `k` elements of a linear order, the increasing pairs with both endpoints in `s`
are the images of the increasing pairs of `Fin k` under the increasing enumeration of `s`
(`Finset.mem_map_prodMap_orderEmbOfFin_iff`). This restricts a function of the entries `i < j` of
a matrix to a principal minor.

Deleting the elements of a finset `S` of `Fin n` and renumbering the remaining ones in increasing
order renumbers the positions `0, …, n` by `Finset.collapse S`, the number of remaining elements
in front of a position. It is monotone, increases by one exactly when passing a remaining element,
and is inverse to the increasing enumeration `Sᶜ.orderEmbOfFin` of the remaining elements
(`Finset.collapse_orderEmbOfFin`, `Finset.orderEmbOfFin_collapse`).

Mapping the sorted list of `s` along an embedding that is strictly antitone on `s` gives the
sorted list of the image in reversed order; in particular, sorting the points of a finset of
`Fin n` moved along the reversal `Fin.rev` reverses the list of their images.

Moving the points of a finset `B` of `Fin n` along the rotation `finRotate n` (`i ↦ i + 1`, the
last position going to `0`) commutes with sorting up to a cyclic rotation of the list.

The `i`-th smallest element of `s` has exactly `i` elements of `s` below it, and it satisfies a
predicate closed under passing to smaller elements exactly when more than `i` elements of `s` do.
For a finset of `Fin n`, its value is at least `i`.

Removing the position of `i` from the increasing enumeration of `s` gives the increasing
enumeration of `s.erase i`.

Every nonempty finset can be listed by a monotone sequence strictly increasing through its first
`card` entries, starting at its minimum and reaching its maximum at index `card - 1`
(`Finset.exists_strictMonoOn_Iic_surj`).

If every element of `I` is at most `s ≤ t`, the sequence `⊥`, the elements of `I` in increasing
order, `s`, then constantly `t`, is monotone in `ℕ`, `Finset.monotone_bot_orderEmbOfFin_snoc`.

The differences of consecutive elements of the sorted list of a finset `s`, closed up by a value
`c`, form the image of `s` under any map giving the distance to the next element of `s`, and the
distance to `c` from the largest element
(`Finset.coe_zipWith_sub_sort_tail_append_singleton_eq_map`).

In a linear order, the sorted list of `T` splits at any `a` into the sorted elements below `a`
followed by the sorted elements at least `a` (`Finset.sort_eq_sort_filter_lt_append`); when
`a ∈ T`, the latter list is `a` followed by the sorted elements above `a`
(`Finset.sort_filter_le_eq_cons`), and if `b > a` is the next element of `T` after `a`, the
elements above `a` are those at least `b` (`Finset.filter_lt_eq_filter_le`).

Sorting the interval `[a, b)` of natural numbers lists `a, a + 1, …, b - 1`, `Nat.sort_Ico`.

The support-enlargement and adjacent-swap ordered-product lemmas are adapted from
`Mei/Algebra/BigOperators/Group/Finset/Ordered.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`3d2e9c869ee44c41ae9c7b5c6e2042898430d0ca` (Apache 2.0), originally authored by Codex.
-/

public section

namespace Finset

variable {α : Type*} (r : α → α → Prop) [DecidableRel r] [IsTrans α r] [Std.Antisymm r]
  [Std.Total r] [DecidableEq α]

section LinearOrder

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {s : Finset α} {f : α → β}

section OrderedProduct

variable {ι M : Type*} [LinearOrder ι] [Monoid M]

end OrderedProduct

section Collapse

variable {n : ℕ}

end Collapse

/-- Removing the position of `i` from the increasing enumeration of `s` gives the increasing
enumeration of `s.erase i`. -/
theorem removeNth_orderEmbOfFin_symm_eq {I : Type*} [LinearOrder I]
    (i : I) (s : Finset I) (hi : i ∈ s) {n : ℕ} (hsCard : s.card = n + 1)
    (hn : (s.erase i).card = n) :
    ((s.orderIsoOfFin hsCard).symm ⟨i, hi⟩).removeNth (fun j ↦ s.orderEmbOfFin hsCard j) =
      (s.erase i).orderEmbOfFin hn := by
  let e : Fin (n + 1) ↪o I := s.orderEmbOfFin hsCard
  let k : Fin (n + 1) := (s.orderIsoOfFin hsCard).symm ⟨i, hi⟩
  have hek : e k = i :=
    congrArg Subtype.val ((s.orderIsoOfFin hsCard).apply_symm_apply ⟨i, hi⟩)
  apply orderEmbOfFin_unique
  · intro j
    exact mem_erase.mpr ⟨fun h ↦ k.succAbove_ne j (e.injective (h.trans hek.symm)),
      orderEmbOfFin_mem s hsCard _⟩
  · exact e.strictMono.comp (Fin.strictMono_succAbove k)

end LinearOrder

section SortedDifferences

variable {β : Type*} [LinearOrder β] [Sub β]

end SortedDifferences

end Finset

namespace Nat

end Nat
