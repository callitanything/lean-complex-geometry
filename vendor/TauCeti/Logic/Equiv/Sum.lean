/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Logic/Equiv/Sum.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Equiv.Sum

/-!
# Equivalences of sum types

For `a : α`, the elements of `α ⊕ β` other than `Sum.inl a` are the disjoint union of the
elements of `α` other than `a` and of `β`. This file records this equivalence,
`Equiv.sumSubtypeNe`, which identifies the columns left after deleting the column `Sum.inl a` of a
matrix whose columns are indexed by `α ⊕ β`.

Similarly, if `e : α ≃ β ⊕ γ`, the elements of `α` outside the image of `β` are identified with
`γ` (`Equiv.complRangeSymmInl`). This counts the new elements when `α` is presented as an old part
`β` together with new elements indexed by `γ`, as for the cells of a CW complex built from a
subcomplex by attaching cells.

The constructor equations for `Equiv.subtypeSum` compute the equivalence between a subtype of
a sum and the sum of the two restricted subtypes, in both directions.

`Equiv.quotSumLiftRel` splits a quotient of a sum into two quotients when the relation
has no steps between the summands.

The lemmas `Equiv.sumSigmaDistrib_apply_sigmaMap_inl` and `Equiv.sumSigmaDistrib_apply_sigmaMap_inr`
compute Mathlib's `Equiv.sumSigmaDistrib` on the two parts of a disjoint union indexed by a sum,
included by `Sigma.map`. They are not simp lemmas: Mathlib's simp lemma
`Equiv.sumSigmaDistrib_apply` rewrites their left-hand sides first.

`Equiv.sumRightComm` swaps the last two summands of `(α ⊕ β) ⊕ γ`, the right-handed analogue of
Mathlib's `Equiv.sumAssoc` and `Equiv.sumComm`; it is its own inverse up to swapping `β` and `γ`.

`Equiv.sumInterleave` regroups four pairs of summands into the sum of their left and right
components, using Mathlib’s four-way commutations. Its application lemmas compute the image of
each summand.
-/

public section

namespace Equiv

/-- For `e : α ≃ β ⊕ γ`, the elements of `α` outside the image of `β` correspond to `γ`, through
`e`. -/
def complRangeSymmInl {α β γ : Type*} (e : α ≃ β ⊕ γ) : ↥(Set.range (e.symm ∘ Sum.inl))ᶜ ≃ γ :=
  (e.subtypeEquiv fun x ↦ not_congr
    ⟨fun ⟨b, hb⟩ ↦ ⟨b, by rw [← hb, Function.comp_apply, Equiv.apply_symm_apply]⟩,
      fun ⟨b, hb⟩ ↦ ⟨b, by rw [Function.comp_apply, hb, Equiv.symm_apply_apply]⟩⟩).trans <|
    (Set.equivOfEq Set.compl_range_inl).trans (Equiv.Set.rangeInr _ _)

/-- `Equiv.complRangeSymmInl e x` is the `γ`-component of `e x`. -/
@[simp]
theorem inr_complRangeSymmInl_apply {α β γ : Type*} (e : α ≃ β ⊕ γ)
    (x : ↥(Set.range (e.symm ∘ Sum.inl))ᶜ) : Sum.inr (e.complRangeSymmInl x) = e x := by
  rcases hex : e x with b | c
  · exact absurd ⟨b, by rw [Function.comp_apply, ← hex, Equiv.symm_apply_apply]⟩ x.property
  · simp [complRangeSymmInl, Equiv.Set.rangeInr, hex]

/-- The inverse of `Equiv.complRangeSymmInl e` sends `c` to `e.symm (Sum.inr c)`. -/
@[simp]
theorem coe_complRangeSymmInl_symm_apply {α β γ : Type*} (e : α ≃ β ⊕ γ) (c : γ) :
    (e.complRangeSymmInl.symm c : α) = e.symm (Sum.inr c) :=
  (e.symm_apply_eq.2 (by rw [← inr_complRangeSymmInl_apply, apply_symm_apply])).symm

section SumRightComm

variable (α β γ : Type*)

end SumRightComm

section SumInterleave

variable (α₁ α₂ β₁ β₂ γ₁ γ₂ δ₁ δ₂ : Type*)

end SumInterleave

end Equiv
