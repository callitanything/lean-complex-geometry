/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Cellular/EulerCharacteristic/MorseInequalities.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Algebra.Homology.EulerCharacteristic.MorseInequalities
public import TauCeti.Algebra.Homology.ModuleCat.Finrank
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Singular

/-!
# The Morse inequalities for CW complexes

Let `(C, D)` be a relative CW complex with `cᵢ` relative `i`-cells, and let `bᵢ` be the rank of
the relative singular homology `Hᵢ(C, D; M)` with coefficients in a finitely generated module `M`
over a ring `k` with rank--nullity and the strong rank condition, such as a division ring or
`ℤ`.  Applying the Morse inequalities for chain complexes to the cellular chain complex, and the
cellular--singular comparison, gives:

* **weak inequalities** `bᵢ ≤ cᵢ · rank M`
  (`TauCeti.finrank_singularHomology_complexBasePair_le`);
* **strong inequalities**
  `bₙ - bₙ₋₁ + ⋯ ± b₀ ≤ (cₙ - cₙ₋₁ + ⋯ ± c₀) · rank M`, which need only finitely many cells
  through degree `n`
  (`TauCeti.sum_range_neg_one_pow_mul_finrank_singularHomology_complexBasePair_le`);
* **the Morse polynomial identity**
  `∑ᵢ₌₀ⁿ cᵢ rank M · tⁱ = ∑ᵢ₌₀ⁿ bᵢ tⁱ + (1 + t) Q(t)` in `ℕ[t]` when there are no
  `(n + 1)`-cells, where the coefficient of `tⁱ` in `Q` is the rank of the cellular differential
  in degree `i + 1` for `i < n`, and zero otherwise
  (`TauCeti.sum_range_monomial_natCard_cell_mul_finrank_eq`).

The same statements for the ordinary singular homology of an absolute CW complex are obtained
through the quotient map for the empty subspace.  When the cells of a CW model of a manifold
correspond to the critical points of a Morse function, with an `i`-cell for each critical point of
index `i`, these are the Morse inequalities for that function.

## References

* J. Milnor, *Morse Theory*, Section 5.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Theorem 2.35.
-/

public section

noncomputable section

open CategoryTheory Module Topology Topology.RelCWComplex
open Polynomial (monomial)

universe w

namespace TauCeti

variable {X : Type w} [TopologicalSpace X] [T2Space X] {k : Type w} [Ring k] [StrongRankCondition k]
  [HasRankNullity.{w} k]

section Relative

variable {D : Set X} (C : Set X) [RelCWComplex C D] (M : ModuleCat.{w} k) [Module.Finite k M]

/-- **The strong Morse inequalities for a CW pair.**  If there are finitely many relative cells
through degree `n`, then `bₙ - bₙ₋₁ + ⋯ ± b₀ ≤ (cₙ - cₙ₋₁ + ⋯ ± c₀) · rank M`, where `bᵢ` is the
rank of the relative singular homology and `cᵢ` the number of relative `i`-cells. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_complexBasePair_le {n : ℕ}
    (hfinite : ∀ i ≤ n, Finite (cell C i)) :
    ∑ i ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - i) * finrank k ((complexBasePair C).singularHomology M i : ModuleCat k) ≤
      finrank k M * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * Nat.card (cell C i) := by
  simp_rw [← (cellularSingularHomologyIso C M _).toLinearEquiv.finrank_eq]
  refine ((cellularChainComplex C M).sum_range_neg_one_pow_mul_finrank_homology_le n fun i hi ↦
    have := hfinite i hi
    finite_cellularChainComplex_X C M i).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have := hfinite i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  rw [finrank_cellularChainComplex_X_of_hasRankNullity]
  push_cast
  ring

end Relative

section Absolute

variable (C : Set X) [CWComplex C] (M : ModuleCat.{w} k) [Module.Finite k M]

end Absolute

end TauCeti
