/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Logic/Function/Extend.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Data.Int.Init
public import Mathlib.Data.Set.Inclusion
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Tactic.Coe

/-!
# Extending functions along injections

A function `a` on `ℕ` extends to `ℤ` along the cast `ℕ → ℤ` by `Function.extend`, with a
fallback function `e` supplying the values off the range of the cast. This file records that the
negative integers lie off that range, so the extension agrees with the fallback there.
Translated extensions can be checked before the anchor and at natural-number offsets.
For a function constant before a natural anchor, extending its tail and translating gives
the same integer function as extending the original function.

A function `g` on a subset `t` extends to the whole type along `Subtype.val`, for instance by
zero. Restricting `g` to a smaller subset `s` before extending does not change the extension at
the points which lie in `s` as soon as they lie in `t`.

A dependent function on the range of an injection `f` extends to the whole index type, for
instance by a fallback function, so restriction `g ↦ fun i ↦ g (f i)` of dependent functions
along `f` is surjective.

Extensions by zero along postcomposition vanish on functions having a value outside the
range of the postcomposed map.

## Main results

* `Function.extend_apply_of_mem_range`: on the range of any map, extension evaluates the
  original function at the preimage chosen by `Function.invFun`.
* `Function.extend_natCast_of_neg`: the extension of `a` along `ℕ → ℤ` with fallback `e` takes
  the value `e n` at every negative integer `n`.
* `Function.Injective.extend_comp_extend`: extension along a composite `f₂₃ ∘ f₁₂` is the iterated
  extension, provided only the outer map `f₂₃` is injective.
* `Function.extend_eq_of_forall`, `Function.extend_subtypeVal_eq`, and
  `Function.extend_prodMap_subtypeVal_eq`: `Function.extend` evaluates to the fallback at a point
  whenever the extended function agrees with the fallback on every preimage of that point (including
  vacuously off the range).
* `Function.extend_subtypeVal_comp_inclusion`: extending a function on `t` and extending its
  restriction to `s ⊆ t` agree at every point of `s` and every point outside `t`.
* `Function.extend_comp_eq_of_forall_notMem_range`: a function agreeing with the fallback off
  the range of a map is the extension of its restriction.
* `Function.FactorsThrough.apply_extend_eq_apply`: gluing. Functions given on blocks of
  coordinates that agree where the blocks meet glue to one function, at which every functional
  of one block takes its value at that block's function.
* `Function.Injective.surjective_pi_comp_right`: restriction of dependent functions along an
  injection is surjective.
-/

public section

namespace Function

/-- Extending a function on `t` along `Subtype.val`, or first restricting it to a subset `s ⊆ t`,
gives the same value at a point `a` that lies in `s` whenever it lies in `t`: both are `g a` if
`a ∈ s`, and both are the fallback `e a` if `a ∉ t`. -/
theorem extend_subtypeVal_comp_inclusion {α β : Type*} {s t : Set α} (h : s ⊆ t) (g : t → β)
    (e : α → β) {a : α} (ha : a ∈ t → a ∈ s) :
    extend Subtype.val (g ∘ Set.inclusion h) e a = extend Subtype.val g e a := by
  by_cases hat : a ∈ t
  · exact (Subtype.val_injective.extend_apply _ e ⟨a, ha hat⟩).trans
      (Subtype.val_injective.extend_apply g e ⟨a, hat⟩).symm
  · have has : a ∉ s := fun has ↦ hat (h has)
    rw [extend_apply' _ _ _ fun ⟨b, hb⟩ ↦ has (hb ▸ b.property),
      extend_apply' _ _ _ fun ⟨b, hb⟩ ↦ hat (hb ▸ b.property)]

end Function

namespace Function

end Function
