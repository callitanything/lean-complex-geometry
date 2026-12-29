/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/BigOperators/Ring/List.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Module.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Varying and permuting the factors of a list product in a ring

In an `R`-algebra `A`, the product of a list is affine in each factor. In particular, shifting one
factor `a` by the scalar `algebraMap R A c` changes the product by `c` times the product of the
list with that factor deleted. This is the step that centres one letter of a word at a time.

A map `δ` of a possibly noncommutative, nonassociative semiring with cancellative addition
obeying the Leibniz rule `δ (a * b) = δ a * b + a * δ b` sends an ordered product
`f 0 * ⋯ * f (n - 1)`, bracketed to the right, to the sum, over the positions `k`, of the same
product with the factor `f k` replaced by `δ (f k)`. The rule covers both a derivation of a
commutative ring and the inner derivation `⁅a, -⁆` of an associative ring, which is how the
commutator with a Lie generator acts on a word in a universal enveloping algebra.

Expanding the `n`-th power of a finite sum in a noncommutative semiring gives one ordered
product for every word of length `n` in the summands.

A ring homomorphism sending each scalar `c i • 1` to `d i • 1` carries the ordered product
`(M₀ - c₀ • 1) ⋯ (M_{m-1} - c_{m-1} • 1)` to the ordered product of the images, as for a change
of coefficients of matrices.

If the factors of an ordered product `x 0 * ⋯ * x (n - 1)` pairwise anticommute, permuting them
multiplies the product by the sign of the permutation. The factors need not square to zero, so this
covers graded-commutative rings such as Milnor K-theory, where a product with a repeated factor can
be nonzero. A factor that anticommutes with all the others and does square to zero, such as a
generator of an exterior algebra, kills every product in which it occurs twice.

## Main results

* `List.prod_append_sub_algebraMap_cons`:
  `(l₁ ++ (a - algebraMap R A c) :: l₂).prod = (l₁ ++ a :: l₂).prod - c • (l₁ ++ l₂).prod`.
* `TauCeti.map_prod_ofFn_of_leibniz`: the Leibniz rule for an ordered product of `n` factors.
* `TauCeti.map_list_prod_ofFn_sub_smul_one`: a ring homomorphism sending each `c i • 1` to
  `d i • 1` maps `∏ (M i - c i • 1)` to `∏ (φ (M i) - d i • 1)`, in order.
* `List.prod_ofFn_comp_swap_castSucc_succ`: interchanging two neighbouring anticommuting factors
  negates the product.
* `List.prod_ofFn_comp_perm`: for pairwise anticommuting factors,
  `(ofFn (x ∘ σ)).prod = sign σ • (ofFn x).prod`.
* `List.mul_prod_ofFn_comp_succAbove`: for pairwise anticommuting factors, moving `x j` from the
  front of the product of the others to its position `j` costs the sign `(-1) ^ j`.
* `List.prod_mul_eq_neg_one_pow_length_smul_mul`: moving a factor `y` that anticommutes with every
  member of `l` past the product of `l` costs the sign `(-1) ^ l.length`.
* `List.prod_mul_eq_zero_of_mem`, `List.prod_mul_prod_eq_zero_of_mem`: a square-zero factor `y`
  anticommuting with the others and occurring twice kills the product.
* `TauCeti.sum_pow_eq_sum_prod_ofFn`: in a noncommutative semiring, `(∑ i, f i) ^ n` is the sum
  over all words `w : Fin n → ι` of the ordered products `f (w 0) * ⋯ * f (w (n - 1))`.
-/

public section

namespace List

section Algebra

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

end Algebra

section Anticommute

variable {A : Type*} [Ring A]

end Anticommute

end List

namespace TauCeti

variable {A : Type*} [NonAssocSemiring A] [IsLeftCancelAdd A]

/-- **The Leibniz rule for an ordered product.** On a semiring `A` with cancellative addition, a
map `δ` with `δ (a * b) = δ a * b + a * δ b` sends the product `f 0 * (f 1 * ⋯ * f (n - 1))`,
bracketed to the right as `List.prod` does, to the sum over `k` of the same product with its
`k`-th factor replaced by `δ (f k)`. For `n = 0` this says `δ 1 = 0`. The semiring need be neither
commutative nor associative, and `δ` need not be additive. -/
theorem map_prod_ofFn_of_leibniz (δ : A → A) (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    {n : ℕ} (f : Fin n → A) :
    δ (List.ofFn f).prod = ∑ k, (List.ofFn (Function.update f k (δ (f k)))).prod := by
  induction n with
  | zero => simpa using hδ 1 1
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, hδ, ih, Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    · simp only [List.ofFn_succ, List.prod_cons, Function.update_self,
        Function.update_of_ne (Fin.succ_ne_zero _)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [List.ofFn_succ, List.prod_cons, Function.update_of_ne (Fin.succ_ne_zero k).symm]
      congr 3
      funext i
      simp only [Function.update_apply, Fin.succ_inj]

end TauCeti
