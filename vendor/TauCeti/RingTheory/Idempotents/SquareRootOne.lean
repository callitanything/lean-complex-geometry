/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/RingTheory/Idempotents/SquareRootOne.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Algebra.Star.SelfAdjoint

import Mathlib.Tactic.Abel

/-!
# The idempotents cut out by a square root of one

Let `A` be an algebra over a commutative ring `R` in which `2` is invertible, and let `ω : A`. The
element

`TauCeti.halfOneAdd R ω = ½ (1 + ω)`

and its companion `TauCeti.halfOneAdd R (-ω) = ½ (1 - ω)` always add up to `1`
(`TauCeti.halfOneAdd_add_halfOneAdd_neg`) and always differ by `ω`
(`TauCeti.halfOneAdd_sub_halfOneAdd_neg`). As soon as `ω * ω = 1` they are moreover orthogonal
(`TauCeti.halfOneAdd_mul_halfOneAdd_neg`) and therefore idempotent
(`TauCeti.isIdempotentElem_halfOneAdd`): a square root of one always cuts out a **complementary
orthogonal pair** of idempotents. The right ideals `e₊ A` and `e₋ A` are two-sided, and the
resulting decomposition is one of rings, only when the idempotents are central, which is more than
this file assumes. An element commutes with `ω` exactly when it commutes with both idempotents
(`TauCeti.commute_halfOneAdd_iff`), and elements written in the form `e₊ a + e₋ b` then multiply
componentwise (`TauCeti.halfOneAdd_mul_add_mul`).

Nothing here is specific to any one algebra:
`TauCeti/LinearAlgebra/CliffordAlgebra/OddSplitting.lean` runs it on a central odd square root of
one in a Clifford algebra, where the two blocks turn out to be copies of the even subalgebra.

Mathlib has `IsIdempotentElem` and its complement API
(`IsIdempotentElem.of_mul_add`, `IsIdempotentElem.one_sub_mul_self`), which is what the proofs below
consume, but not the passage from a square root of one to the idempotent pair.

## Main definitions

* `TauCeti.halfOneAdd`: the element `½ (1 + ω)`. No property of `ω` is built into it, so that the
  complementary idempotent is literally the same construction applied to `-ω`.

## Main results

* `TauCeti.halfOneAdd_add_halfOneAdd_neg`, `TauCeti.halfOneAdd_sub_halfOneAdd_neg`: the pair is
  complementary, and its difference recovers `ω`.
* `TauCeti.halfOneAdd_smul_add_halfOneAdd_neg_smul`: in every module, each vector is the sum of
  its images under the pair.
* `TauCeti.isUnit_two_of_invertible_two`: `2` is a unit of every algebra over a ring in which `2`
  is invertible.
* `TauCeti.halfOneAdd_smul_eq_self_iff`, `TauCeti.halfOneAdd_smul_eq_zero_iff`: for any `ω`, the
  fixed vectors of `½ (1 + ω)` are the `1`-eigenvectors of `ω` and its kernel is the
  `-1`-eigenspace.
* `TauCeti.isSelfAdjoint_halfOneAdd`: `½ (1 + ω)` is self-adjoint along with `ω`.
* `TauCeti.halfOneAdd_mul_halfOneAdd_neg`, `TauCeti.isIdempotentElem_halfOneAdd`: for a square root
  of one the pair is orthogonal and idempotent.
* `TauCeti.mul_halfOneAdd`, `TauCeti.mul_halfOneAdd_neg`: `ω` acts on the two idempotents by
  `1` and `-1`, so in every module they project onto the `±1`-eigenvectors of `ω`.
* `TauCeti.commute_halfOneAdd_iff`, `TauCeti.centralizer_halfOneAdd`: `½ (1 + ω)` commutes with
  the same elements as `ω`, so the two have the same centralizer.
* `TauCeti.mul_halfOneAdd_eq_halfOneAdd_neg_mul`: an element anticommuting with `ω` exchanges the
  two idempotents.
* `TauCeti.map_halfOneAdd`: algebra homomorphisms carry the pair of `ω` to the pair of its image.
* `TauCeti.halfOneAdd_mul_add_mul`: **the multiplication rule** `(e₊ a + e₋ b) (e₊ c + e₋ d)
  = e₊ (a c) + e₋ (b d)`, for `a` and `b` commuting with `ω`.
-/

public section

namespace TauCeti

variable (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A] [Invertible (2 : R)]

/-- The element `½ (1 + ω)` of an `R`-algebra, for `2` invertible in `R`.

It is idempotent when `ω * ω = 1` (`TauCeti.isIdempotentElem_halfOneAdd`), and then
`halfOneAdd R (-ω) = ½ (1 - ω)` is the complementary idempotent. No property of `ω` is built into
the definition, so that the two idempotents are literally the same construction applied to `ω` and
to `-ω`. -/
noncomputable def halfOneAdd (ω : A) : A := (⅟2 : R) • (1 + ω)

/-- The defining formula for `TauCeti.halfOneAdd`. -/
theorem halfOneAdd_def (ω : A) : halfOneAdd R ω = (⅟2 : R) • (1 + ω) := (rfl)

variable {ω : A}

/-- **`½ (1 + ω)` cuts out the `1`-eigenvectors of `ω`**: `ω · ½ (1 + ω) = ½ (1 + ω)` when `ω`
squares to `1`. -/
theorem mul_halfOneAdd (hsq : ω * ω = 1) : ω * halfOneAdd R ω = halfOneAdd R ω := by
  rw [halfOneAdd_def, mul_smul_comm, mul_add, mul_one, hsq, add_comm]

end TauCeti
