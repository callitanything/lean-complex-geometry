/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/GroupWithZero/Indicator.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Commute
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Logic.Pairwise

/-!
# Indicator functions and supports in a monoid with zero

A family `x` commuting pairwise on a set `s` extends by zero outside `s`, via `Set.indicator`, to a
family commuting pairwise everywhere, since `0` commutes with every element. Multiplying a function
`g` by a function equal to `1` on the support of `g` does not change `g`; pointwise, `a * b = b` and
`a • b = b` as soon as `a = 1` whenever `b ≠ 0`.

## Main results

* `TauCeti.mul_eq_right_of_ne_zero_imp_eq_one`, `TauCeti.smul_eq_right_of_ne_zero_imp_eq_one`: if
  `b ≠ 0` implies `a = 1`, then `a * b = b` and `a • b = b`.
* `Set.Pairwise.pairwise_commute_indicator`: the family `s.indicator x` commutes pairwise.
* `Set.EqOn.mul_eq_right`, `Set.EqOn.mul_eq_left`: if `f = 1` on `Function.support g`, then
  `f * g = g` and `g * f = g`.
-/

public section

open scoped Function

namespace TauCeti

/-- If `a = 1` whenever `b ≠ 0`, then `a • b = b`. -/
theorem smul_eq_right_of_ne_zero_imp_eq_one {R M : Type*} [MonoidWithZero R] [Zero M]
    [MulActionWithZero R M] {a : R} {b : M} (h : b ≠ 0 → a = 1) : a • b = b := by
  by_cases hb : b = 0
  · rw [hb, smul_zero]
  · rw [h hb, one_smul]

end TauCeti

namespace Set

variable {ι M₀ : Type*} [MulZeroClass M₀]

section Support

variable {α M : Type*} [MulZeroOneClass M] {f g : α → M}

end Support

end Set
