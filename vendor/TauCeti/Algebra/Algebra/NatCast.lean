/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Algebra/NatCast.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.Defs

/-!
# Natural numbers invertible in algebras

A natural number that is a unit in `K` stays nonzero in every nontrivial `K`-algebra `L`. Results
stated over an extension, such as the separable closure `Kˢ`, often need `(m : L) ≠ 0`, while the
hypothesis available is `IsUnit (m : K)`, which holds for every `m ≠ 0` in an algebra over a
characteristic-zero semifield, such as a `ℚ`-algebra.

In an algebra over a characteristic-zero semifield `K` (for instance `K = ℚ`) every positive
natural number is invertible. Over any semifield `K`, the natural multiple `m • ·` and the scalar
`m⁻¹`, taken in `K`, cancel in every module over a `K`-algebra whenever `(m : K) ≠ 0`. Over a
characteristic-zero semifield every `k + 1` is nonzero, so in an algebra over it, choosing the
termwise integral of a power series to have zero constant coefficient gives a right inverse of
differentiation; integrating a derivative recovers only the terms of positive degree.

The hypotheses `[Semifield K] [CharZero K] [Algebra K A]` of the three unit lemmas, and their
explicit base argument `K`, follow Mathlib's `IsUnit.natCast_factorial_of_algebra`.

## Main results

* `IsUnit.natCast_of_algebra`: if a natural number is a unit in `K` then it is a unit in `L`.
* `IsUnit.ofNat_of_algebra`: if a numeral is a unit in `K` then it is a unit in `L`.
* `IsUnit.natCast_ne_zero_of_algebra`: if `(m : K)` is a unit then `(m : L) ≠ 0`.
* `TauCeti.isUnit_natCast_of_ne_zero`, `TauCeti.isUnit_natCast_add_of_ne_zero`,
  `TauCeti.isUnit_natCast_add_one`: every nonzero natural number (in particular `(m : A) + k` for
  `k ≠ 0` and `(m : A) + 1`) is a unit in an algebra `A` over a characteristic-zero semifield `K`.

The remaining results hold over any semifield `K` (the first `k + 1` cancellation even over any
division semiring); in each, the inverse is taken in `K` and then mapped into the algebra or used
as a scalar.

* `TauCeti.natCast_mul_algebraMap_inv`, `TauCeti.ofNat_mul_algebraMap_inv`: `m · (1 / m) = 1` in a
  `K`-algebra, for a natural number or a numeral `m` with `(m : K) ≠ 0`;
  `TauCeti.algebraMap_inv_mul_ofNat` is the numeral form `(1 / m) · m = 1`.
* `TauCeti.algebraMap_mul_algebraMap_inv`: `a · (1 / a) = 1` in `A` for `a` in the base `R` of a
  scalar tower `R → K → A`, when `a` is nonzero in `K`.
* `TauCeti.nsmul_algebraMap_inv_natCast_smul`, `TauCeti.algebraMap_inv_natCast_smul_nsmul`:
  `m • (1 / m) • a = a` and `(1 / m) • m • a = a` in a module over a `K`-algebra, when
  `(m : K) ≠ 0`.
* `TauCeti.inv_natCast_add_one_smul_mul_natCast_add_one`: `(k + 1)⁻¹ • (a * (k + 1)) = a` in a
  semiring that is a module over a division semiring `K`, when `(k : K) + 1 ≠ 0`.
* `TauCeti.algebraMap_inv_natCast_add_one_smul_natCast_add_one_mul`:
  `(1 / (k + 1)) • ((k + 1) * a) = a` in a semiring that is a module over a `K`-algebra, when
  `(k : K) + 1 ≠ 0`.
-/

public section

namespace TauCeti

/-- In a scalar tower `R → K → A` over a semifield `K`, multiplying by the image of `a : R` and by
the image of `a⁻¹ : K` cancel, provided `a` is nonzero in `K`; `natCast_mul_algebraMap_inv` is the
case of a natural number. -/
@[simp]
theorem algebraMap_mul_algebraMap_inv {R K A : Type*} [CommSemiring R] [Semifield K] [Semiring A]
    [Algebra R K] [Algebra K A] [Algebra R A] [IsScalarTower R K A] {a : R}
    (ha : algebraMap R K a ≠ 0) : algebraMap R A a * algebraMap K A (algebraMap R K a)⁻¹ = 1 := by
  have h : algebraMap R A a = algebraMap K A (algebraMap R K a) := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_one_smul]
  rw [h, ← map_mul, mul_inv_cancel₀ ha, map_one]

/-- Multiplying by a natural number `m` and by the image of `m⁻¹ : K` cancel in an algebra over a
semifield `K`, provided `m` is nonzero in `K`. -/
@[simp]
theorem natCast_mul_algebraMap_inv {K A : Type*} [Semifield K] [Semiring A] [Algebra K A] {m : ℕ}
    (hm : (m : K) ≠ 0) : (m : A) * algebraMap K A (m : K)⁻¹ = 1 := by
  simpa using algebraMap_mul_algebraMap_inv (R := ℕ) (A := A) (by simpa using hm)

end TauCeti
