/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Morse/CriticalPoints/Count.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Data.Set.Card
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Topology.ConnectedComponents
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Counting critical points

Critical points of a real function `f : M → ℝ` are counted, in total (`TauCeti.totalCriticalCount`)
and by Morse index (`TauCeti.criticalCount`), with values in `ℕ∞`: an infinite critical set has
count `⊤`, never a junk natural number.

The counts of a Morse function on a compact manifold are finite, the counts by index add up to the
total count, and replacing `f` by `-f` exchanges the indices `j` and `dim M - j`. These counts are
the coefficients of the Morse polynomial in the Morse inequalities.

The total critical count is additive over a finite partition of `M` into open sets, such as its
connected components, and over a disjoint union `M ⊕ M'`. On a compact boundaryless manifold with at
least two points a continuous function has at least two critical points, a maximum and a minimum;
on a compact boundaryless manifold of positive dimension every component carries at least two
critical points of a continuous function, so a continuous function with fewer than four critical
points lives on a preconnected manifold. In dimension zero every point is critical, so the count is
the number of points: `1` on a point and `0` on the empty manifold. Every point is a critical point
of a constant function, so on a nonempty manifold of positive dimension a constant function has
count `⊤`.

## Main declarations

* `TauCeti.criticalCount` and `TauCeti.totalCriticalCount`: the extended counts of critical points,
  with `TauCeti.criticalCount_eq_zero_iff`, `TauCeti.criticalCount_eq_zero_of_odd`,
  `TauCeti.natCard_sep_criticalPoints_manifoldMorseIndex_eq_toNat_criticalCount`,
  `TauCeti.natCard_criticalPoints_manifoldMorseIndex_eq_toNat_criticalCount`,
  `TauCeti.sum_criticalCount_eq_totalCriticalCount`, `TauCeti.IsMorse.totalCriticalCount_ne_top`,
  `TauCeti.two_le_totalCriticalCount`, `TauCeti.IsMorse.criticalCount_neg` and
  `TauCeti.criticalCount_const_smul_of_pos`.
* `TauCeti.totalCriticalCount_comp_subtypeVal` and `TauCeti.totalCriticalCount_sumElim`: critical
  counts on an open submanifold and on a disjoint union `M ⊕ M'`.
* `TauCeti.totalCriticalCount_of_isEmpty`, `TauCeti.totalCriticalCount_of_subsingleton`,
  `TauCeti.totalCriticalCount_const` and `TauCeti.totalCriticalCount_const_eq_top`: the count on
  the empty manifold, in dimension zero and for a constant function, which is `⊤` on a nonempty
  manifold of positive dimension.
* `TauCeti.totalCriticalCount_eq_finsum_connectedComponents`: the total count is the sum of the
  counts in the connected components, when there are finitely many.
* `TauCeti.totalCriticalCount_eq_sum` and `TauCeti.totalCriticalCount_eq_sum_connectedComponents`:
  additivity of the total count over finite open partitions and over connected components.
* `TauCeti.two_mul_card_connectedComponents_le_totalCriticalCount` and
  `TauCeti.preconnectedSpace_of_totalCriticalCount_lt_four`: on a compact boundaryless manifold of
  positive dimension each component carries at least two critical points of a continuous function,
  so fewer than four critical points force the manifold to be preconnected.
* `TauCeti.exists_isMinOn_isMaxOn_of_totalCriticalCount_eq_two`: a continuous function on a compact
  boundaryless manifold with exactly two critical points is constant or has them as its minimum and
  maximum.
* `TauCeti.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum`,
  `TauCeti.toNat_totalCriticalCount_modEq_sum_range_neg_one_pow_mul_toNat_criticalCount` and
  `TauCeti.IsMorse.sum_range_neg_one_pow_mul_toNat_criticalCount_neg`: the signed count
  `∑ᵢ (-1)ⁱ cᵢ` is the sum of `(-1)^λ` over the critical points, it has the parity of the number
  of critical points, and the signed counts of `f` and `-f` differ by the factor `(-1)ᵐ`.
* `TauCeti.criticalCount_zero_ne_zero` and `TauCeti.IsMorse.criticalCount_finrank_ne_zero`: on a
  nonempty compact boundaryless manifold the minimum is a critical point of index `0` and, for a
  Morse function, the maximum is one of index the dimension.
* `TauCeti.manifoldMorseIndex_eq_zero_of_unique_index_zero`: the only critical point of index `0`
  has index `0`, since a point of minimum is a critical point of index `0`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963, §2.
-/

public section

open Function Set Filter Topology
open TopologicalSpace (Opens)
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ}

variable (I) in
/-- The number of critical points of `f` of Morse index `j`, in `ℕ∞`; it is `⊤` when there are
infinitely many. -/
noncomputable def criticalCount (f : M → ℝ) (j : ℕ) : ℕ∞ :=
  {x ∈ criticalPoints I f | manifoldMorseIndex I f x = j}.encard

/-- The critical count in index `j` is the extended cardinality of the critical points of index
`j`. -/
theorem criticalCount_def (j : ℕ) :
    criticalCount I f j = {x ∈ criticalPoints I f | manifoldMorseIndex I f x = j}.encard := (rfl)

/-- The signed count `∑ᵢ (-1)ⁱ cᵢ` of the critical points of `f`, by index, is the sum of `(-1)^λ`
over the critical points, `λ` being the Morse index, when the critical set is finite.
Here `n` is any bound for the dimension of `M`. -/
theorem sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum (h : (criticalPoints I f).Finite)
    {n : ℕ} (hn : Module.finrank ℝ E ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (criticalCount I f i).toNat =
      ∑ x ∈ h.toFinset, (-1 : ℤ) ^ manifoldMorseIndex I f x := by
  rw [← sum_card_filter_nsmul_eq_sum_comp fun x _ ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (manifoldMorseIndex_le_finrank.trans hn))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : {x ∈ criticalPoints I f | manifoldMorseIndex I f x = i} =
      ↑({x ∈ h.toFinset | manifoldMorseIndex I f x = i} : Finset M) := by
    ext x
    simp
  rw [criticalCount_def, hi, encard_coe_eq_coe_finsetCard]
  simp [mul_comm]

section Compact

variable [IsManifold I 1 M] [CompactSpace M]

end Compact

/-! ### Critical points of extreme index -/

section Extreme

variable [I.Boundaryless] [CompactSpace M] [Nonempty M]

end Extreme

end TauCeti
