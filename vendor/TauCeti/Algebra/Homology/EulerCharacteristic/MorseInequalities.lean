/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/EulerCharacteristic/MorseInequalities.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Algebra.BigOperators.AlternatingSum
public import TauCeti.Algebra.Homology.EulerCharacteristic.ChainComplex
public import TauCeti.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.AlternatingSum

/-!
# The Morse inequalities for chain complexes of modules

Let `K` be a chain complex of modules indexed by `ℕ` over a ring `k` with rank--nullity and the
strong rank condition, such as a division ring or `ℤ`, with differentials `Kᵢ₊₁ ⟶ Kᵢ`, and write
`cᵢ = rank Kᵢ`, `bᵢ = rank Hᵢ(K)` and `qᵢ = rank im (Kᵢ₊₁ ⟶ Kᵢ)`, with `q₋₁ = 0`.  When `Kᵢ` is
finitely generated, rank--nullity gives `cᵢ = bᵢ + qᵢ + qᵢ₋₁`, and this file draws the three
numerical consequences that are known as the Morse inequalities when `K` is the cellular chain
complex of a CW model of a manifold whose cells correspond to the critical points of a Morse
function.  Since `finrank` is `0` on modules of infinite rank, each needs finitely generated
terms.

* **Weak inequalities.**  `bᵢ ≤ cᵢ` whenever `Kᵢ` is finitely generated, which holds for any
  homological complex and is proved with the other rank bounds for complexes of modules
  (`HomologicalComplex.finrank_homology_le_finrank_X`).
* **Strong inequalities.**  For every `n` such that `K₀, …, Kₙ` are finitely generated,
  `bₙ - bₙ₋₁ + ⋯ ± b₀ ≤ cₙ - cₙ₋₁ + ⋯ ± c₀`
  (`ChainComplex.sum_range_neg_one_pow_mul_finrank_homology_le`).
* **The Morse polynomial identity.**  If `K₀, …, Kₙ` are finitely generated and `Kₙ₊₁ ⟶ Kₙ`
  vanishes, then `∑ᵢ₌₀ⁿ cᵢ tⁱ = ∑ᵢ₌₀ⁿ bᵢ tⁱ + (1 + t) Q(t)` in `ℕ[t]`, where `Q(t) = ∑ᵢ₌₀ⁿ⁻¹ qᵢ tⁱ`
  records the ranks of the differentials (`ChainComplex.sum_range_monomial_finrank_X_eq`).
  Without the vanishing hypothesis the identity holds after adding `qₙ tⁿ⁺¹` to the left side
  (`ChainComplex.sum_range_monomial_finrank_X_add_monomial_eq`).

The polynomial identity implies the strong inequalities, since the alternating partial sums of
the coefficients of `(1 + t) Q(t)` are the coefficients of `Q`, which are natural numbers.  The
weak inequalities and the Euler--Poincaré equality alone do not imply it: the counts
`c = (2, 0, 0, 2)` and `b = (1, 0, 0, 1)` satisfy both, while `c₁ - c₀ < b₁ - b₀`.

Conversely, the strong inequalities together with the Euler--Poincaré equality imply the
polynomial identity, which is how it is obtained when no chain complex is at hand.  For sequences
of natural numbers `b` and `c`:

* `TauCeti.le_of_forall_sum_range_neg_one_pow_mul_le`: the strong inequalities give `b ≤ c`.
* `TauCeti.sum_range_neg_one_pow_mul_eq_of_le_succ`: the bounds in adjacent degrees give equality
  of the Euler sums through `n` when `c (n + 1) ≤ b (n + 1)`.
* `TauCeti.exists_sum_range_monomial_eq_add_mul`: if the strong inequalities hold below degree
  `n` and the Euler--Poincaré equality holds in degree `n`, then
  `∑ᵢ₌₀ⁿ cᵢ tⁱ = ∑ᵢ₌₀ⁿ bᵢ tⁱ + (1 + t) Q(t)` with `Q ∈ ℕ[t]`, and the coefficient of `tⁱ` in `Q`
  is the gap `(cᵢ - cᵢ₋₁ + ⋯ ± c₀) - (bᵢ - bᵢ₋₁ + ⋯ ± b₀)` in the `i`-th strong inequality.
* `TauCeti.eq_of_forall_sum_range_neg_one_pow_mul_le`: **the lacunary principle.** If the strong
  inequalities hold in every degree and no two consecutive `cᵢ` are both nonzero, then `b = c`.

## References

* J. Milnor, *Morse Theory*, Section 5.
* R. Bott, *Lectures on Morse theory, old and new*, Bulletin of the American Mathematical
  Society 7 (1982), 331--358, Section 1.
-/

public section

open CategoryTheory Module Polynomial

universe u v

namespace TauCeti

/-- The gap `(cₘ - cₘ₋₁ + ⋯ ± c₀) - (bₘ - bₘ₋₁ + ⋯ ± b₀)` in the `m`-th strong Morse inequality
for sequences `b` and `c` of natural numbers. -/
private def strongGap (b c : ℕ → ℕ) (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - j) * c j -
    ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - j) * b j

/-- The gaps `sₘ` in the strong Morse inequalities satisfy `sₘ₊₁ = cₘ₊₁ - bₘ₊₁ - sₘ`. -/
private theorem strongGap_succ (b c : ℕ → ℕ) (m : ℕ) :
    strongGap b c (m + 1) = c (m + 1) - b (m + 1) - strongGap b c m := by
  rw [strongGap, strongGap, sum_range_succ_neg_one_pow_sub_mul,
    sum_range_succ_neg_one_pow_sub_mul]
  abel

/-- If consecutive alternating partial sums satisfy the strong inequalities and the next term
of the upper sequence is at most that of the lower sequence, the Euler sums agree. -/
theorem sum_range_neg_one_pow_mul_eq_of_le_succ {b c : ℕ → ℕ} {n : ℕ}
    (h : ∀ m ∈ ({n, n + 1} : Finset ℕ), ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - i) * b i ≤
      ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - i) * c i) (hs : c (n + 1) ≤ b (n + 1)) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * b i =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * c i := by
  have h₀ : 0 ≤ strongGap b c n := sub_nonneg.2 (h n (by simp))
  have h₁ : 0 ≤ strongGap b c (n + 1) := sub_nonneg.2 (h (n + 1) (by simp))
  rw [strongGap_succ] at h₁
  have heq : strongGap b c n = 0 := by omega
  rw [strongGap, sub_eq_zero, sum_range_neg_one_pow_sub_mul,
    sum_range_neg_one_pow_sub_mul] at heq
  exact (mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.2 one_ne_zero)) heq).symm

end TauCeti

section

variable {k : Type u} [Ring k] [StrongRankCondition k] [HasRankNullity.{v} k]

namespace ChainComplex

variable (K : ChainComplex (ModuleCat.{v} k) ℕ)

/-- **The strong Morse inequalities.**  If the terms of `K` through degree `n` are finitely
generated, then `bₙ - bₙ₋₁ + ⋯ ± b₀ ≤ cₙ - cₙ₋₁ + ⋯ ± c₀`, where `bᵢ` is the rank of `Hᵢ(K)` and
`cᵢ` that of `Kᵢ`.  The difference of the two sides is the rank of `Kₙ₊₁ ⟶ Kₙ`. -/
theorem sum_range_neg_one_pow_mul_finrank_homology_le (n : ℕ)
    (hfinite : ∀ i ≤ n, Module.Finite k (K.X i)) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * finrank k (K.homology i) ≤
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * finrank k (K.X i) := by
  -- Pull the sign `(-1) ^ n` out of both sums.
  rw [TauCeti.sum_range_neg_one_pow_sub_mul, TauCeti.sum_range_neg_one_pow_sub_mul,
    K.sum_range_finrank_X_eq_sum_range_finrank_homology_add n hfinite]
  -- The two sides now differ by `((-1) ^ n) ^ 2 * dim im (Kₙ₊₁ ⟶ Kₙ) ≥ 0`.
  have hsq : ((-1 : ℤ) ^ n) ^ 2 = 1 := by rw [pow_right_comm, neg_one_sq, one_pow]
  have hq : (0 : ℤ) ≤ finrank k (LinearMap.range (K.d (n + 1) n).hom) := Nat.cast_nonneg _
  linear_combination -(finrank k (LinearMap.range (K.d (n + 1) n).hom) : ℤ) * hsq + hq

end ChainComplex

end
