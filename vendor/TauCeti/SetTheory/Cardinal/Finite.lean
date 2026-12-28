/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/SetTheory/Cardinal/Finite.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Denumerable
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Finite and extended cardinalities

Mathlib's `Nat.card_pi` computes the cardinality of a product `∀ i, X i` over a finite index type.
This file allows an arbitrary index type, provided that all factors outside a finite set `s` have
exactly one element: the product then has the cardinality of its factors over `s`. Such products
arise as restricted-product-like objects, for instance a cohomology group of a product of modules
in which only finitely many factors contribute.

The file also compares the ranges of two maps `f` and `f'` with `e' ∘ f = f' ∘ e`, where `e` is
surjective and `e'` is injective on the range of `f`: `e'` maps the range of `f` bijectively onto
the range of `f'`.
For instance, two linear maps intertwined by linear equivalences on the source and on the target
have ranges of the same cardinality; this is a counting step of exact-sequence arguments.

For countable types, equality of extended natural cardinalities also gives an equivalence,
including when both types are infinite. A finite nonempty power `κ → ι` of an infinite type `ι`
has the cardinality of `ι`, so it is equivalent to `ι`; for instance, for a cover indexed by an
infinite type, the index tuples of a Čech term are in bijection with the indices.

Finally, the cardinality `Nat.card` of an infinite type is `0`, and `0` is coprime only to `1`, so a
type whose cardinality is coprime to that of an infinite type has `Nat.card` equal to `1`, and in
particular is a subsingleton. For the same reason a type whose `Nat.card` is a power `q ^ k` of a
nonzero `q` is finite, with no finiteness assumed; this is how a field given by `Nat.card K = q ^ 2`
is shown finite.

Mathlib's `Cardinal.sum` is the cardinal sum over an arbitrary index type; over a finite index
type it agrees with the `Finset` sum, as needed to read `rank_directSum` as a finite sum of ranks.

Mathlib counts the strictly increasing pairs of a finite linear order with
`Fintype.card_product_filter_lt`; `Fintype.natCard_subtype_lt` records the same count as a
`Nat.card`, as needed to count by `Nat.card` the entries above the diagonal of a matrix over a
ring.

## Main results

* `ENat.card_subtype_natCast_lt`: the naturals strictly below `k : ℕ∞` have extended
  cardinality `k`.
* `Finite.eq_or_eq_of_card_le_two`: two distinct elements exhaust a finite type of
  cardinality at most two.
* `Fintype.sum_eq_add_of_natCard_le_two`: so a sum over such a type is the sum of the values at
  the two elements.

* `TauCeti.natCard_fun_le`: `Nat.card (α → β) ≤ Nat.card β ^ Nat.card α` for arbitrary types,
  extending Mathlib's `Nat.card_fun` beyond a finite domain.
* `Nat.card_pi_eq_prod_of_card_eq_one`: `Nat.card (∀ i, X i) = ∏ i ∈ s, Nat.card (X i)` when every
  factor outside `s` has cardinality one.
* `Nat.card_sigma_eq_finsum`: `Nat.card (Σ i, β i) = ∑ᶠ i, Nat.card (β i)` for finite fibres, where
  both sides are `0` if infinitely many fibres are nonempty.
* `Nat.card_sigma_of_forall_card_eq`: `Nat.card (Sigma β) = d * Nat.card α` when every fibre has
  `Nat.card` equal to `d`, for arbitrary (possibly infinite) types, where `Nat.card` of an infinite
  type is `0`.
* `Nat.card_subtype_of_forall_eq`: on a type with a single member `a`, a subtype `{b // P b}` has
  cardinality `1` or `0` according as `P a` holds.
* `Nat.card_range_eq_card_range_of_comp_eq`: `Nat.card (Set.range f) = Nat.card (Set.range f')`
  when `e' ∘ f = f' ∘ e` with `e` surjective and `e'` injective on the range of `f`.
* `TauCeti.nonempty_pi_equiv_of_infinite`: for infinite `ι` and finite nonempty `κ`, the type
  `κ → ι` is equivalent to `ι`.
* `TauCeti.finite_iff_of_natCard_eq`: nonempty types with equal `Nat.card` are either both finite or
  both infinite.
* `TauCeti.finite_of_natCast_card_ne_zero`: a type whose cardinality has a nonzero cast in an
  additive monoid with one is finite, since `Nat.card` vanishes on infinite types.
* `TauCeti.isUnit_natCard_pi_iff`: the cardinality of a product `∀ i, X i` over a finite index
  type is a unit of a commutative semiring exactly when the cardinality of every factor is.
* `TauCeti.finite_of_natCard_eq_pow` and `TauCeti.one_lt_of_natCard_eq_pow`: a type `α` with
  `Nat.card α = q ^ k` for some `q ≠ 0` is finite, and if it is nontrivial then `1 < q`. Neither
  assumes `[Finite α]`.
* `Nat.card_lt_card_of_injective_of_notMem`: an injective map into a finite type that misses a
  point has a domain of smaller cardinality.
* `Nat.Coprime.subsingleton_of_infinite`: if `Nat.card α` and `Nat.card β` are coprime and `α` is
  infinite, then `β` is a subsingleton.
* `Fintype.natCard_subtype_lt`: the strictly increasing pairs of a finite linear order `α` are
  `(Fintype.card α).choose 2` many, as a `Nat.card`.
* `Cardinal.sum_eq_finsetSum`: `Cardinal.sum f = ∑ i, f i` over a finite index type.
-/

public section

namespace Nat

/-- **A sigma type with constant fibre cardinality.** If every fibre `β a` has `Nat.card` equal to
`d`, then `Nat.card (Sigma β) = d * Nat.card α`. This holds for arbitrary types, with `Nat.card` of
an infinite type equal to `0`: an infinite fibre forces `d = 0`, and with `d = 0` the fibres are
empty or infinite, while with `d > 0` an infinite base makes the sigma type infinite. -/
theorem card_sigma_of_forall_card_eq {α : Type*} {β : α → Type*} {d : ℕ}
    (h : ∀ a, Nat.card (β a) = d) : Nat.card (Sigma β) = d * Nat.card α := by
  by_cases hfib : ∀ a, Finite (β a)
  · by_cases hα : Finite α
    · have := Fintype.ofFinite α
      rw [Nat.card_sigma]
      simp [h, mul_comm]
    · have := not_finite_iff_infinite.1 hα
      rw [Nat.card_eq_zero_of_infinite (α := α), mul_zero]
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · have hempty (a : α) : IsEmpty (β a) :=
          (Nat.card_eq_zero.1 (h a)).resolve_right (not_infinite_iff_finite.2 (hfib a))
        have : IsEmpty (Sigma β) := ⟨fun c ↦ (hempty c.1).false c.2⟩
        exact Nat.card_of_isEmpty
      · have hne (a : α) : Nonempty (β a) := (Nat.card_pos_iff.1 (h a ▸ hpos)).1
        have : Infinite (Sigma β) :=
          Infinite.of_surjective Sigma.fst fun a ↦ ⟨⟨a, (hne a).some⟩, rfl⟩
        exact Nat.card_eq_zero_of_infinite
  · obtain ⟨a, ha⟩ := not_forall.1 hfib
    have := not_finite_iff_infinite.1 ha
    have hd0 : d = 0 := (h a).symm.trans Nat.card_eq_zero_of_infinite
    have : Infinite (Sigma β) := Infinite.of_injective (Sigma.mk a) sigma_mk_injective
    rw [hd0, zero_mul]
    exact Nat.card_eq_zero_of_infinite

end Nat

namespace TauCeti

end TauCeti

namespace Finite

end Finite

namespace Fintype

end Fintype

namespace Cardinal

universe u v

end Cardinal
