/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Ring/NegOnePow.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.Cofinite

/-!
# Powers of negative one in a ground ring

This file provides the cast to a ground ring of Mathlib's unit-valued sign character
`Int.negOnePow : ℤ → ℤˣ`; the cast factors through `ℤ`.

## Main definitions

* `TauCeti.negOnePowCast`: the scalar `(-1) ^ e` in a ground ring.

## Main results

* `TauCeti.negOnePowCast_eq_of_even_sub`: exponents of the same parity give the same sign.
* `TauCeti.negOnePowCast_mul_finsum`: multiplication by a ground-ring sign commutes with `finsum`.
* `TauCeti.negOnePowCast_sum`: the sign of a finite sum is the product of the signs of its terms.
* `TauCeti.sum_range_negOnePowCast_telescope`: an alternating sum of products, in which one
  factor is replaced by a two-term correction, telescopes.
* `TauCeti.negOnePow_smul_eq_negOnePowCast_smul`: the unit-valued sign and its ground-ring cast
  induce the same scalar action on a module.
* `TauCeti.negOnePowCast_smul_mem`: the ground-ring signs preserve every additive subgroup.
* `TauCeti.map_negOnePowCast_smul`: additive homomorphisms commute with the ground-ring signs.
* `TauCeti.negOnePow_smul_eq_self_of_neg_one_eq_one`: the signs act trivially when `-1 = 1` in
  the ground ring.
* `Int.negOnePow_smul_negOnePow_smul`, `TauCeti.neg_one_pow_smul_neg_one_pow_smul`: the
  unit-valued sign and the power `(-1) ^ n` act as involutions.
* `TauCeti.neg_one_pow_smul_mem`: the power `(-1) ^ j` from the scalars preserves every additive
  subgroup.
* `TauCeti.neg_one_pow_mul_succ_div_two_succ`: the signs of successive triangular numbers, as
  natural-number powers of `-1`.
* `TauCeti.neg_one_pow_mul_succ_div_two_mul_neg_one_pow_mul_succ_div_two`: the signs of the
  triangular numbers of `a`, `b` and `a + 1 + b` combine to `(-1) ^ ((a + 1) (b + 1))`.
* `Int.negOnePow_mul_one_sub`, `Int.negOnePow_mul_two_sub`,
  `Int.negOnePow_mul_self_sub_mul_self`: signs of quadratic products.
* `Int.negOnePow_sub_sub_one`, `Int.negOnePow_eq_neg_of_odd_sub`,
  `Int.negOnePow_mul_negOnePow_sub`, `Int.negOnePow_add_one_sub`,
  `TauCeti.negOnePow_mul_negOnePow_of_even`: the parity identities behind the sign cancellations
  of twisted differentials.
* `Int.negOnePow_mul_negOnePow_mul_neg`: the sign `(-1) ^ (d (q - d))` of a reindexing by `d`.
* `Int.negOnePow_mul_mul_negOnePow`: the signs `(-1) ^ (n d)` and `(-1) ^ n` combine to
  `(-1) ^ (n (d + n))`.
* `TauCeti.negOnePow_smul_op_smul_negOnePow_smul_op_smul`: reassociating two right actions past
  two signs.
-/

public section

universe uR uA uI uM

namespace TauCeti

section NegOnePowCast

variable {R : Type uR} [Ring R]

section

variable {A : Type uA} [AddCommGroup A] [Module R A]

end

variable {A : Type uA}

end NegOnePowCast

section NegOnePowSMul

variable {A : Type uA} [AddGroup A]

/-- The sign `(-1) ^ n`, acting through any monoid with a distributive negation, acts as an
involution. -/
@[simp]
theorem neg_one_pow_smul_neg_one_pow_smul {R : Type uR} [Monoid R] [HasDistribNeg R]
    {B : Type uA} [MulAction R B] (n : ℕ) (b : B) :
    (-1 : R) ^ n • (-1 : R) ^ n • b = b := by
  rw [smul_smul, ← pow_add, Even.neg_one_pow ⟨n, rfl⟩, one_smul]

end NegOnePowSMul

section Parity

/-- The signs `(-1) ^ T(n)` of the triangular numbers `T(n) = n (n + 1) / 2` satisfy
`(-1) ^ T(a) * (-1) ^ T(b) = (-1) ^ ((a + 1) (b + 1)) * (-1) ^ T(a + 1 + b)`, since
`T(a + 1 + b) = T(a) + T(b) + (a + 1) (b + 1)`. -/
theorem neg_one_pow_mul_succ_div_two_mul_neg_one_pow_mul_succ_div_two {M : Type uM} [Monoid M]
    [HasDistribNeg M] (a b : ℕ) :
    (-1 : M) ^ (a * (a + 1) / 2) * (-1) ^ (b * (b + 1) / 2) =
      (-1) ^ ((a + 1) * (b + 1)) * (-1) ^ ((a + 1 + b) * (a + 1 + b + 1) / 2) := by
  obtain ⟨x, hx⟩ := Nat.even_mul_succ_self a
  obtain ⟨y, hy⟩ := Nat.even_mul_succ_self b
  have h : (a + 1 + b) * (a + 1 + b + 1) / 2 = x + y + (a + 1) * (b + 1) := by
    rw [show (a + 1 + b) * (a + 1 + b + 1) = a * (a + 1) + b * (b + 1) + 2 * ((a + 1) * (b + 1))
      by ring, hx, hy]
    omega
  -- `(-1) ^ ((a + 1) * (b + 1))` is central, since `-1` is, and squares to one.
  have hc : Commute ((-1 : M) ^ ((a + 1) * (b + 1))) ((-1) ^ (x + y)) :=
    (Commute.neg_one_left _).pow_left _
  rw [show a * (a + 1) / 2 = x by omega, show b * (b + 1) / 2 = y by omega, h, pow_add,
    hc.left_comm, ← pow_add _ ((a + 1) * (b + 1)), Even.neg_one_pow ⟨_, rfl⟩, mul_one,
    pow_add]

end Parity

section OppositeAction

variable {A : Type uA} {M : Type uM} [Monoid A] [AddCommGroup M] [DistribMulAction Aᵐᵒᵖ M]

end OppositeAction

section CommRing

variable {R : Type uR} [CommRing R]

end CommRing

end TauCeti
