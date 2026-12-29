/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/BigOperators/Group/Finset/Indicator.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Data.Set.Pairwise.Basic

/-!
# Finite products of indicators

At a point `x ∈ t i`, a finite product `∏ j ∈ s, (t j).mulIndicator (f j) x` over pairwise disjoint
sets `t j` reduces to its `i`-th factor `f i x`, since every other factor is `1`
(`Finset.prod_mulIndicator_apply_of_mem`). Additively, a sum of indicators of pairwise disjoint
sets takes at `x ∈ t i` the value of its `i`-th summand (`Finset.sum_indicator_apply_of_mem`).
For the fibres of a map `a` into a finite type, the sum over all labels takes at `x` the value of
the summand labelled `a x` (`Finset.sum_indicator_preimage_singleton_apply`).
A product over `s` of the multiplicative indicator of a preimage `q ⁻¹' S` regroups along the
fibres of `q` into a product over `s.image q` (`Finset.prod_mulIndicator_preimage`, additively
`Finset.sum_indicator_preimage`).
This is how step functions `∑ i, 1_{t i} • c i` on a finite partition are evaluated; in
particular, a map `φ` with `φ 0 = 0` passes through a finite sum of indicators of constants on
pairwise disjoint sets (`Finset.comp_sum_indicator`).
For pairwise disjoint sets, a product of multiplicative indicators is one plus the sum of
the corresponding indicators of `f i - 1` (`Finset.prod_mulIndicator_eq_one_add_sum_indicator`).

If `g` is injective on `s`, the function `s.mulIndicator (f ∘ g)` reads `f` along `g` on `s` and
is `1` off `s`, so it takes each value of `f` at most once. Hence a finite product over `t` of
`h (s.mulIndicator (f ∘ g) j)`, for any `h` with `h 1 = 1`, is the product of `h (f k)` over the
image under `g` of the points of `t` in `s` (`Finset.prod_apply_mulIndicator_comp_eq_prod_image`).
With `h = ‖·‖ ^ r` this compares the `ℓᵖ` sums of a reindexed sequence with those of the original.
-/

public section

open Set

namespace Finset

variable {ι κ β : Type*} [CommMonoid β]

/-- On a family of pairwise disjoint sets, a product of multiplicative indicators takes at
`x ∈ t i` the value of the `i`-th factor. -/
@[to_additive /-- On a family of pairwise disjoint sets, a sum of indicators takes at `x ∈ t i`
the value of the `i`-th summand. -/]
theorem prod_mulIndicator_apply_of_mem {s : Finset ι} {t : ι → Set κ}
    (hs : (s : Set ι).PairwiseDisjoint t) {i : ι} (hi : i ∈ s) {x : κ} (hx : x ∈ t i)
    (f : ι → κ → β) : ∏ j ∈ s, (t j).mulIndicator (f j) x = f i x := by
  rw [prod_eq_single_of_mem i hi fun j hj hji ↦ mulIndicator_of_notMem
    (Set.disjoint_left.1 (hs hi hj hji.symm) hx) _, mulIndicator_of_mem hx]

end Finset
