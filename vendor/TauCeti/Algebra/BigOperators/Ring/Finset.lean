/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/BigOperators/Ring/Finset.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Identities for finite sums and products in commutative rings

`Finset.sq_dvd_prod_sub_one_sub_sum_add_card` expands a product of elements congruent to `1`
modulo `r`, up to terms divisible by `r ^ 2`. Its additive counterpart is exact:
`Fintype.sum_eq_card_add_sum_sub_one` writes the sum of a family equal to `1` outside a finset `s`
as `card ι + ∑ i ∈ s, (g i - 1)`.

## Scaling weighted sums of natural numbers

In a commutative semiring, multiplying a weighted sum `∑ᵢ sᵢ cᵢ` of natural numbers `cᵢ` by a
natural number `d` gives the weighted sum `∑ᵢ sᵢ (cᵢ d)` of the products, computed in `ℕ`. This
turns inequalities for counts `cᵢ` weighted by a dimension `d`, such as the strong Morse
inequalities with coefficients in a `d`-dimensional space, into inequalities for the sequence
`cᵢ d` of natural numbers.

## Replacing the factors of a triple product by constants

`TauCeti.sum_sum_sum_mul_sub_eq` writes the difference between a triple sum
`∑ x, ∑ y, ∑ z, a x y * b x z * c y z` and the sum of the constant product of the three constants
over all triples, `(#s₀ * #s₁ * #s₂) * (p * q * r)`, as a sum of three one-factor discrepancies.

## Reassociating a row, a matrix and a column

`TauCeti.sum_sum_mul_mul_eq` is `Matrix.dotProduct_mulVec` written with sums over finsets:
`∑ⱼ (∑ᵢ aᵢ bᵢⱼ) cⱼ = ∑ᵢ aᵢ ∑ⱼ bᵢⱼ cⱼ`.

## Weights of total weight one

`TauCeti.sum_mul_const_of_sum_eq_one`: weights of total weight `1` average a constant to itself.

## Coefficients of a Cauchy product

`TauCeti.sum_range_mul_pow_mul_mul_pow_sub`: the `n`-th term
`∑_{k ≤ n} uₖ ζᵏ v_{n-k} ζ^{n-k}` of the Cauchy product of `∑ uₖ ζᵏ` and `∑ vₖ ζᵏ` is
`ζⁿ ∑_{k ≤ n} uₖ v_{n-k}`.

`TauCeti.sum_range_mul_pow_sub_mul_sum_range_mul_pow_sub`: the same product with the coefficients
written in reverse order, `∑_{i ≤ m₁} fᵢ A^{m₁ - i}` times `∑_{j ≤ m₂} gⱼ A^{m₂ - j}`, is
`∑_{k ≤ m₁ + m₂} (∑_{i ≤ k} fᵢ g_{k - i}) A^{m₁ + m₂ - k}` when `f` and `g` vanish above `m₁` and
`m₂`.

## Restricting a weighted sum to the points in a set

`Finset.sum_filter_mem_mul_eq`: when the weight `w` vanishes outside a set `U`, the weighted sum
`∑ s ∈ S, w s * r s` only sees the points of `S` lying in `U`.

## Pairing antisymmetric kernels

`Finset.sum_sum_mul_eq_neg_sum_mul_sum_of_antisymm` transposes a weighted double sum of an
antisymmetric kernel, expressing it as the negative pairing of its row sums with the weight.

## Factors annihilated by a multiplier

`Finset.mul_prod_add_eq_of_mul_eq_zero`: if `a * e = 0`, then
`a * ∏ l ∈ s, (g l + e) = a * ∏ l ∈ s, g l`.

## Products of `±1`

`Finset.prod_eq_one_or_neg_one`: a finite product of elements each equal to `1` or `-1` is
`1` or `-1`.

`Finset.prod_ne_one_iff_eq_neg_one`: when `-1 ≠ 1`, such a product differs from `1` exactly when
it equals `-1`.

## Extracting exponents from products of powers

`Finset.eq_of_prod_pow_mul_eq`: over an additively torsion-free commutative ring, if
`(∏ b, x b ^ u b) * r = (∏ b, x b ^ w b) * r` for every `x : ι → R` and some `r ≠ 0`, then
`u a = w a` for every `a`.
-/

public section

namespace TauCeti

/-- Scaling a weighted sum of natural numbers `cᵢ` by a natural number `d` gives the same weighted
sum of the products `cᵢ d`: `d ∑ᵢ sᵢ cᵢ = ∑ᵢ sᵢ (cᵢ d)`. This turns the strong inequalities for
counts `cᵢ` weighted by the dimension `d` of a coefficient space into strong inequalities for the
sequence `cᵢ d`. -/
theorem natCast_mul_sum_mul_natCast {ι R : Type*} [CommSemiring R] (d : ℕ) (s : ι → R)
    (c : ι → ℕ) (t : Finset ι) :
    (d : R) * ∑ i ∈ t, s i * c i = ∑ i ∈ t, s i * ((c i * d : ℕ) : R) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

end TauCeti

namespace Finset

end Finset
