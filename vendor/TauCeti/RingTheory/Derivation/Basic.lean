/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/RingTheory/Derivation/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Basic properties of derivations

A derivation vanishes on the image `(n : A)` of a natural number (`Derivation.map_natCast`). A
numeric literal `(OfNat.ofNat n : A)` with `2 ≤ n` is not syntactically such a cast, so `simp`
does not apply that lemma to it. This file adds the literal form `Derivation.map_ofNat`, so that
`simp` differentiates polynomial expressions with numeric coefficients, for instance partial
derivatives `MvPolynomial.pderiv i (3 * X 0 ^ 2)`. A derivation also annihilates `n`-th powers
whenever `(n : A) = 0`, for instance `p`-th powers in characteristic `p`
(`Derivation.map_pow_eq_zero_of_natCast_eq_zero`).

A derivation differentiates a finite product termwise: `D (∏ i ∈ s, f i)` is the sum over
`j ∈ s` of `D (f j)` times the product of the other factors. In particular, a derivation `δ`
with `δ tⱼ = δᵢⱼ` sends a monomial `∏ⱼ tⱼ ^ βⱼ` to `βᵢ ∏ⱼ tⱼ ^ (β - eᵢ)ⱼ`, and its `n`-th
iterate sends it to `βᵢ (βᵢ - 1) ⋯ (βᵢ - n + 1) ∏ⱼ tⱼ ^ (β - n eᵢ)ⱼ`.

Iterates of a derivation remain linear over the scalars, so they commute with finite scalar
linear combinations. On products they satisfy the general Leibniz rule
`Dⁿ (a * b) = ∑ (n choose i) Dⁱ a Dⁿ⁻ⁱ b`, and they commute with multiplication by an element
whose derivative vanishes. If `D (D N) = 0`, then `Dⁱ (N ^ p)` is `p (p - 1) ⋯ (p - i + 1)` times
`D N ^ i * N ^ (p - i)`; so when also `D (D L) = 0`, `Dᵏ` kills `N ^ p * L ^ q` once `p + q < k`.
The iterates of a multiple `b • D` by `b : A` are combinations
`(b • D)^[n] = ∑ k ≤ n, c n k * D^[k]` of the iterates of `D`, with coefficients
`c n k = smulIterCoeff D b n k` given by an explicit recursion; the coefficient of `D` in
`(b • D)^[n + 1]` is `(b • D)^[n] b`. The same coefficients expand `(b • X) ^ n` for every
operator `X` on an `A`-module with the Leibniz rule `X (c • m) = c • X m + D c • m`, such as the
covariant derivative of a connection along `D`; the iterates of `b • D` are the case `X = D`.

Over a ring, the derivative of the total inverse `Ring.inverse a` is `-(Ring.inverse a) ^ 2 • D a`,
as for `⅟a`. If `D x = 1`, the divided power `x ^ (j + 1) / (j + 1)!` differentiates to
`x ^ j / j!` whenever `(j + 1)!` is a unit; this holds over any commutative semiring.

An element whose derivative is a unit is squarefree, since a square factor `x * x` of `a` makes
`x` divide `D a`. This detects squarefreeness of a polynomial from a partial derivative that is a
unit, without factoring it.

A derivation over any scalars `S` which vanishes on the image of `R` is `R`-linear
(`Derivation.ofMapAlgebraMap`). An `R`-algebra isomorphism `e : A ≃ₐ[R] B` transports a derivation
`D` of `A` to the derivation `e ∘ D ∘ e⁻¹` of `B` (`Derivation.conjAlgEquiv`).

## Main results

* `Derivation.map_ofNat`: a derivation vanishes on numeric literals.
* `Derivation.map_pow_eq_zero_of_natCast_eq_zero`: a derivation vanishes on `n`-th powers when
  `(n : A) = 0`, for instance on `p`-th powers in characteristic `p`.
* `Derivation.leibniz_prod`: the Leibniz rule for finite products.
* `Derivation.apply_prod_pow_of_apply_eq`: a derivation dual to the `i`-th coordinate
  differentiates a monomial in the coordinates by lowering its `i`-th exponent.
* `Derivation.iterate_apply_prod_pow_of_apply_eq`: the iterates of such a derivation on a
  monomial in the coordinates.
* `Derivation.iterate_sum_smul`: iterated differentiation commutes with scalar linear combinations.
* `Derivation.iterate_apply_mul`: the general Leibniz rule for iterates of a derivation.
* `Derivation.iterate_apply_mul_of_apply_eq_zero`: iterates commute with multiplication by a
  constant.
* `Derivation.iterate_apply_pow_of_apply_apply_eq_zero`: the iterated derivatives of `N ^ p` when
  `D (D N) = 0`.
* `Derivation.iterate_apply_pow_mul_pow_eq_zero`: `Dᵏ (N ^ p * L ^ q) = 0` when `p + q < k` and
  `N`, `L` have vanishing second derivative.
* `Derivation.iterate_apply_pow_of_apply_eq_one`: if `D x = 1`, then `D^[j] (x ^ k)` is the
  descending factorial `k (k - 1) ⋯ (k - j + 1)` times `x ^ (k - j)`.
* `Derivation.iterate_smul_apply`: iterates of scalar multiples of a derivation.
* `Derivation.exists_iterate_smul_eq_zero`: scalar multiples preserve local nilpotence.
* `Derivation.smulIterCoeff`: the coefficients of the expansion of `(b • D)^[n]`, `b : A`.
* `Derivation.smul_pow_eq_sum_of_leibniz`: `(b • X) ^ n` as a combination of the `X ^ k`, for an
  operator `X` with the Leibniz rule along `D`.
* `Derivation.iterate_smul_apply_eq_sum`: `(b • D)^[n]` as a combination of the `D^[k]`.
* `Derivation.iterate_smul_apply_eq_add_sum`: the split expansion of `(b • D)^[n]` for `2 ≤ n`.
* `Derivation.smulIterCoeff_succ_one`: the coefficient of `D` in `(b • D)^[n + 1]`.
* `Derivation.map_smulIterCoeff`: the coefficients are natural in the ring.
* `Derivation.leibniz_ringInverse`: the derivative of `Ring.inverse a`.
* `Derivation.leibniz_ringInverse_factorial_mul_pow_succ`: the derivative of the divided power
  `x ^ (j + 1) / (j + 1)!` when `D x = 1`.
* `Derivation.squarefree_of_isUnit`: an element whose derivative is a unit is squarefree.
* `Derivation.ofMapAlgebraMap`: a derivation killing the image of `R` as an `R`-derivation.
* `Derivation.conjAlgEquiv`: a derivation transported along an algebra isomorphism.
-/

public section

namespace Derivation

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [AddCommMonoid M] [Algebra R A]
  [Module A M] [Module R M] (D : Derivation R A M)

/-- **Leibniz rule for finite products**: `D (∏ i ∈ s, f i)` is the sum over `j ∈ s` of
`D (f j)` times the product of the other factors. -/
theorem leibniz_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ j ∈ s, (∏ i ∈ s.erase j, f i) • D (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, leibniz, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hj ha).symm,
      Finset.prod_insert fun h => ha (Finset.mem_of_mem_erase h), smul_smul]

/-- A derivation that vanishes on each `f j` for `j ∈ s` vanishes on any product of powers
of these elements. -/
theorem apply_prod_pow_eq_zero {ι : Type*} {s : Finset ι} {f : ι → A} {e : ι → ℕ}
    (h : ∀ j ∈ s, D (f j) = 0) : D (∏ j ∈ s, f j ^ e j) = 0 := by
  classical
  rw [leibniz_prod]
  exact Finset.sum_eq_zero fun j hj ↦ by simp [leibniz_pow, h j hj]

/-- A derivation dual to the `i`-th coordinate differentiates a monomial `∏ⱼ tⱼ ^ βⱼ` in the
coordinates to `βᵢ ∏ⱼ tⱼ ^ (β - eᵢ)ⱼ`. -/
theorem apply_prod_pow_of_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : Derivation R A A) {t : ι → A} {i : ι} (ht : ∀ j, δ (t j) = if j = i then 1 else 0)
    (β : ι → ℕ) :
    δ (∏ j, t j ^ β j) = β i • ∏ j, t j ^ (β - Pi.single i 1 : ι → ℕ) j := by
  have hrest : δ (∏ j ∈ Finset.univ.erase i, t j ^ β j) = 0 :=
    δ.apply_prod_pow_eq_zero fun j hj ↦ by simp [ht, Finset.ne_of_mem_erase hj]
  have hcongr : ∏ j ∈ Finset.univ.erase i, t j ^ (β - Pi.single i 1 : ι → ℕ) j =
      ∏ j ∈ Finset.univ.erase i, t j ^ β j :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hcongr, leibniz, hrest,
    leibniz_pow, ht]
  simp only [ite_true, smul_eq_mul, mul_one, nsmul_eq_mul, Pi.sub_apply,
    Pi.single_eq_same]
  ring

section Ring

variable {R A M : Type*} [CommSemiring R] [CommRing A] [Algebra R A] [AddCommGroup M]
  [Module A M] [Module R M]

end Ring

end Derivation

namespace Derivation

section OfMapAlgebraMap

variable {S R A M : Type*} [CommSemiring S] [CommSemiring R] [CommSemiring A] [AddCommMonoid M]
  [Algebra S A] [Algebra R A] [Module A M] [Module S M] [Module R M] [IsScalarTower R A M]

end OfMapAlgebraMap

section ConjAlgEquiv

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B] [Algebra R A]
  [Algebra R B]

end ConjAlgEquiv

section CompDer

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [AddCommMonoid M]
  [AddCommMonoid N] [Algebra R A] [Module A M] [Module R M] [IsScalarTower R A M]
  [Module A N] [Module R N] [IsScalarTower R A N]

end CompDer

end Derivation
