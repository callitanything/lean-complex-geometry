/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Data/SignType/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Sign.Basic
import Mathlib.Algebra.Group.Int.Units

/-!
# Basic facts about the sign

In a linearly ordered division ring, the sign of `x` is `x / |x|`. This is the division form of
Mathlib's `sign_mul_abs`, and it holds at `0` too, since both sides vanish there. Inverses keep
the sign, so the sign of a quotient is the product of the signs, as for Mathlib's `sign_mul`.

In a linearly ordered ring, not necessarily strictly ordered, the sign of a nonzero `1 - x ^ k` is
read off from where `x` lies relative to `± 1`: it is negative for `x > 1`, negative for `x < -1`
and `k` even, and positive otherwise.

In a linearly ordered ring, prescribing the signs of finitely many elements amounts to a single
equation, the vanishing of a sum of squares, together with finitely many strict inequalities.

Multiplying `lc ^ a` and `lc ^ b` by a common nonzero factor `u` does not change the sign of the
product, so when `a + b` is odd the two signs multiply to the sign of `lc`.

The nonzero values `1` and `-1` of `SignType.cast` are units in any monoid with zero and a
distributive negation.

## Main results

* `TauCeti.sign_eq_div_abs`: `sign x = x / |x|`.
* `TauCeti.sign_inv`, `TauCeti.sign_div`: inverses keep the sign, and the sign of a quotient is
  the product of the signs.
* `TauCeti.sign_one_sub_pow`: the sign of a nonzero `1 - x ^ k`.
* `TauCeti.forall_sign_eq_iff_sum_sq_eq_zero_and_pos`: prescribed signs of the entries of a finite
  family as one sum-of-squares equation and positivity conditions.
* `TauCeti.coe_sign_mul_coe_sign_of_ne_zero`: the sign of a nonzero element squares to `1`.
* `TauCeti.sign_mul_pow_mul_sign_mul_pow_of_ne_zero`: the product of the signs of `u * lc ^ a`
  and `u * lc ^ b` is the sign of `lc` when `u ≠ 0` and `a + b` is odd.
* `TauCeti.coe_units_eq_sign_iff`: a unit of `ℤ` is the sign of a nonzero `x` exactly when it is
  `1` exactly when `x` is positive.
* `SignType.isUnit_of_mem_range_cast`: a nonzero element of the range of `SignType.cast`, that is
  `1` or `-1`, is a unit.
* `SignType.sign_eq_self`: a sign is its own sign.
* `SignType.coe_eq_neg_one_or_eq_zero_or_eq_one`: the image of a sign is `-1`, `0` or `1`.
* `SignType.eq_and_eq_of_coe_add_mul_eq`: `a + m b = a' + m b'` in `ℤ` with `m ≥ 2` and nonzero
  signs `b`, `b'` forces `b = b'` and `a = a'`.
* `Int.mem_range_signType_cast_iff`: an integer is the image of a sign if and only if it lies
  between `-1` and `1`.
-/

public section

namespace TauCeti

/-- In a linear order with zero, the sign of a nonzero element squares to `1`, cast into any
`MulOneClass` with a zero and distributive negation. -/
theorem coe_sign_mul_coe_sign_of_ne_zero {R α : Type*} [Zero R] [LinearOrder R]
    [Zero α] [MulOneClass α] [HasDistribNeg α] {r : R} (hr : r ≠ 0) :
    (SignType.sign r : α) * SignType.sign r = 1 := by
  rcases lt_or_gt_of_ne hr with hr | hr <;> simp [sign_neg, sign_pos, hr]

end TauCeti

namespace SignType

end SignType

namespace Int

end Int
