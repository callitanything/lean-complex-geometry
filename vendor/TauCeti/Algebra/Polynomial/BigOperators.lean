/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Polynomial/BigOperators.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Abel

/-!
# Finite sums and products of polynomials

If each factor `f i` of a finite product has degree at most `n i`, then the product has degree at
most `∑ i, n i`, and its coefficient in that degree is the product of the coefficients of the
factors in the degrees `n i`. Mathlib proves this for a uniform bound `n`
(`Polynomial.coeff_prod_of_natDegree_le`) and for two factors
(`Polynomial.coeff_mul_add_eq_of_natDegree_le`); here the bounds may vary with the factor. This is
what is needed to read off the top coefficient of a determinant whose columns have different
degree bounds.

Without degree bounds, the coefficient of `Xⁿ` in a finite product is the sum, over the ways of
writing `n` as a sum of degrees `l i` indexed by the factors (`Finset.finsuppAntidiag`), of the
products of the coefficients `(f i).coeff (l i)` (`Polynomial.coeff_prod`), as for power series
(`PowerSeries.coeff_prod`).

A product of monomials over a list is the monomial of the summed degrees and the ordered product
of the coefficients.

The coefficient of `Xⁿ` in a sum `∑ e ∈ u, X ^ e` of pairwise distinct monomials is `1` if
`n ∈ u` and `0` otherwise (`Polynomial.coeff_sum_X_pow`).

This file also groups products of linear factors according to their constant terms, records
that a sum `∑ j ∈ range N, C (c j) * X ^ (N - j)` has no constant term, bounds by `n` the degree
of the polynomial `∑_{i ≤ n} fᵢ Xⁱ` with coefficient vector `f : Fin (n + 1) → R`
(`Polynomial.natDegree_sum_fin_monomial_le`), and computes the degree
of geometric sums of mixed powers of equal-degree monic polynomials.

The product of a list of monic polynomials is monic, of degree the sum of the degrees
(`Polynomial.monic_prod_map`, `Polynomial.natDegree_prod_map`).

A finite product of powers `(X - a i) ^ m i` of linear factors is monic of degree `∑ i, m i`, and
a power of a linear factor splits off a product of linear factors over a multiset in which its
root occurs often enough, and `∏_{a ∈ D} (X - a)` evaluates to `∏_{a ∈ D} (z - a)`. Moving the
points of `D` by `-a` or multiplying them by `u` translates or scales this product
(`Polynomial.multiset_prod_X_sub_C_map_sub`, `Polynomial.multiset_prod_X_sub_C_map_mul_comp`).
Without zero divisors, a nonzero constant multiple of `∏_{i ∈ s} (X - r i)` has exactly the
roots `r i` with `i ∈ s` (`TauCeti.isRoot_C_mul_prod_X_sub_C_iff`).

It also records that the image of a finite product of polynomials under a ring homomorphism into a
ring without zero divisors has degree the sum of the factors' degrees when each factor's image is
nonzero.

Finally, `Polynomial.exists_eval_div_eq_sum_mul_div` clears common denominators in finite linear
combinations of rational functions `p i / q i`, and
`TauCeti.sum_range_monomial_add_monomial_eq_of_eq_add` turns coefficient relations
`cᵢ = bᵢ + qᵢ + qᵢ₋₁` into the polynomial identity
`∑ᵢ₌₀ⁿ cᵢ Xⁱ + qₙ Xⁿ⁺¹ = ∑ᵢ₌₀ⁿ bᵢ Xⁱ + (1 + X) ∑ᵢ₌₀ⁿ qᵢ Xⁱ`, the shape of the Morse polynomial
identity.
-/

public section

namespace Polynomial

open Finset

section Semiring

variable {R : Type*} [Semiring R]

/-- The polynomial `∑ j ∈ range N, C (c j) * X ^ (N - j)` has no constant term. -/
theorem coeff_zero_sum_C_mul_X_pow_sub (c : ℕ → R) (N : ℕ) :
    (∑ j ∈ range N, C (c j) * X ^ (N - j)).coeff 0 = 0 := by
  rw [finsetSum_coeff]
  refine sum_eq_zero fun j hj ↦ ?_
  rw [coeff_C_mul_X_pow, ite_eq_right_iff]
  have := mem_range.1 hj
  omega

end Semiring

section MapProd

variable {ι R S : Type*} [CommSemiring R] [CommSemiring S] [NoZeroDivisors S] (f : R →+* S)

end MapProd

section ProdXSubCPow

variable {ι R : Type*} [CommRing R]

end ProdXSubCPow

section MonicListProd

variable {ι R : Type*} [Semiring R] {F : ι → R[X]} {d : ι → ℕ}

end MonicListProd

variable {ι R : Type*} [CommSemiring R]

section ProductGrouping

variable [DecidableEq R] (s : Finset ι)

end ProductGrouping

end Polynomial

namespace TauCeti

open Polynomial

end TauCeti
