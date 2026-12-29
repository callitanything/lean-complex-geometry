/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Fredholm/CompactPerturbation.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Fredholm.ClosedRange
public import TauCeti.Analysis.Fredholm.ContinuousFamily
public import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Compact perturbations of Fredholm operators and Atkinson's theorem

A continuous linear map between Banach spaces is Fredholm exactly when it is invertible modulo
compact operators (Atkinson's theorem). Consequently a compact perturbation of a Fredholm operator
is Fredholm, with the same index. This is the last of the three classical stability statements
for the Fredholm index, after finite-rank perturbations (`TauCeti.Analysis.Fredholm.FiniteRank`)
and small perturbations (`TauCeti.Analysis.Fredholm.SmallPerturbation`). The parametrix form is
the one used for elliptic operators, whose parametrices invert them modulo compact remainders.

The starting point is the Riesz--Schauder theory of
`TauCeti.Analysis.Normed.Operator.Compact.RieszTheory`: for a compact operator `K` the kernel of
`1 - K` is finite dimensional and its cokernel is finite dimensional, so `1 - K` is Fredholm.

The two sides of a parametrix `S` of `T` are used separately. If `S ∘ T - 1` is compact, the
identity `x = S (T x) - (S ∘ T - 1) x` is an estimate `‖x‖ ≤ ‖S‖ ‖T x‖ + ‖K x‖` with compact
error, so `T` has finite-dimensional kernel. The same identity makes a bounded sequence with
convergent `T`-images converge along a subsequence, so `T` has closed range, with no completeness
assumption. If `T ∘ S - 1` is compact, the range of `T` contains the range of the Fredholm operator
`T ∘ S`, so it has finite codimension. Conversely, a continuous quasi-inverse of a Fredholm
operator inverts it modulo finite-rank, hence compact, operators. A parametrix of `T` is also a
parametrix of `T + C` for `C` compact, which gives the perturbation statement.

The index statement is then a connectedness argument rather than a new computation: the family
`c ↦ T + c • C` is a continuous family of Fredholm operators over the preconnected parameter space
`𝕜`, so the local constancy of the index proved in `TauCeti.Analysis.Fredholm.ContinuousFamily`
forces the values at `c = 0` and `c = 1` to agree. Additivity of the index under composition
then shows that a parametrix of `T` has index `-index T`.

## Main declarations

* `TauCeti.isFredholm_one_sub` and `TauCeti.isFredholm_one_add`: `1 - K` and `1 + K` are Fredholm
  for `K` compact.
* `ContinuousLinearMap.finiteDimensional_ker_of_isCompactOperator_comp_sub_one` and
  `ContinuousLinearMap.isClosed_range_of_isCompactOperator_comp_sub_one`: an operator with a
  left parametrix modulo compact operators has finite-dimensional kernel and closed range.
* `ContinuousLinearMap.cofg_range_of_isCompactOperator_comp_sub_one`: an operator with a right
  parametrix modulo compact operators has finite-codimensional range.
* `ContinuousLinearMap.exists_isCompactOperator_comp_sub_one_of_comp_eq_one_add_add` and
  `ContinuousLinearMap.cofg_range_of_comp_eq_one_add_add`: an operator that a right parametrix
  inverts only up to a compact operator plus an operator of norm less than one has a right
  parametrix modulo compact operators, hence finite-codimensional range, as for parametrices
  spliced from inverses of approximate models; likewise on the left
  (`ContinuousLinearMap.exists_isCompactOperator_comp_sub_one_of_comp_eq_one_add_add_left`,
  `ContinuousLinearMap.finiteDimensional_ker_of_comp_eq_one_add_add`), and an operator with both
  is Fredholm (`ContinuousLinearMap.IsFredholm.of_comp_eq_one_add_add`).
* `ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one`,
  `ContinuousLinearMap.IsFredholm.exists_isCompactOperator_comp_sub_one` and
  `TauCeti.isFredholm_iff_exists_isCompactOperator_comp_sub_one`: Atkinson's theorem.
* `ContinuousLinearMap.IsFredholm.add_of_isCompactOperator`: a compact perturbation of a Fredholm
  operator is Fredholm.
* `ContinuousLinearMap.IsInvertible.isInvertible_add_of_isCompactOperator_of_injective`: an
  injective compact perturbation of an invertible operator between Banach spaces is invertible.
* `ContinuousLinearMap.index_add_of_isCompactOperator`: a compact perturbation leaves the
  index unchanged.
* `ContinuousLinearMap.index_one_sub_eq_zero` and
  `ContinuousLinearMap.index_one_add_eq_zero`: `1 - K` and `1 + K` have index `0` for `K`
  compact.
* `ContinuousLinearMap.index_eq_neg_of_isCompactOperator_comp_sub_one`: a parametrix modulo
  compact operators has the opposite index.
* `ContinuousLinearMap.IsFredholm.exists_isInvertible_sub_isCompactOperator_of_index_eq_zero`: an
  index-zero Fredholm operator has an invertible compact perturbation.
* `ContinuousLinearMap.IsFredholm.joinedIn_of_isCompactOperator_sub`: an affine compact
  perturbation stays in the Fredholm locus.

The finite-defect completion and affine path are adapted from
[AtiyahSinger/Analysis/FredholmPaths.lean][fredholm-paths] in Lean-Atiyah-Singer.
They are supplementary analytic steps for the Fredholm path argument of Lawson--Michelsohn,
*Spin Geometry*, III §7, Lemmas 7.6--7.7, p. 203.

## References

* F. V. Atkinson, *The normal solubility of linear equations in normed spaces*, Mat. Sbornik
  N.S. 28 (70) (1951), 3--14.
* J. B. Conway, *A Course in Functional Analysis*, Chapter XI.
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, Appendix A.1, whose
  conventions for Fredholm operators are followed here.
* H. B. Lawson, Jr., and M.-L. Michelsohn, *Spin Geometry*, Princeton Mathematical Series 38,
  Princeton University Press, 1989, Chapter III, §7, Lemmas 7.6--7.7, p. 203,
  [DOI](https://doi.org/10.1515/9781400883912).

[fredholm-paths]: https://github.com/alpha-squared-labs/Lean-Atiyah-Singer/blob/09fc7bab3f9ff606901bde4b5a5580470da63a70/AtiyahSinger/Analysis/FredholmPaths.lean
-/

public section

namespace TauCeti

open Module

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **Riesz--Schauder**: a compact perturbation of the identity is a Fredholm operator. -/
theorem isFredholm_one_sub {K : E →L[𝕜] E} (hK : IsCompactOperator K) :
    ContinuousLinearMap.IsFredholm (1 - K : E →L[𝕜] E) :=
  ContinuousLinearMap.IsFredholm.of_finite_ker_coker _
    hK.finiteDimensional_ker_one_sub
    (IsCompactOperator.finiteDimensional_quotient_range_one_sub hK)

/-- **Riesz--Schauder**, in the form in which compact perturbations of the identity arise below. -/
theorem isFredholm_one_add {K : E →L[𝕜] E} (hK : IsCompactOperator K) :
    ContinuousLinearMap.IsFredholm (1 + K : E →L[𝕜] E) := by
  have hneg : IsCompactOperator (-K : E →L[𝕜] E) := by
    simpa only [FunLike.coe_neg] using hK.neg
  have hrw : (1 + K : E →L[𝕜] E) = 1 - (-K) := by abel
  rw [hrw]
  exact isFredholm_one_sub hneg

variable {T C : E →L[𝕜] F} {S : F →L[𝕜] E}

omit [IsRCLikeNormedField 𝕜] [CompleteSpace E] [CompleteSpace F] in
/-- An operator with a left parametrix modulo compact operators has finite-dimensional kernel:
if `S ∘ T - 1` is compact then `ker T` is finite dimensional. No completeness of `E` or `F` is
needed. -/
theorem _root_.ContinuousLinearMap.finiteDimensional_ker_of_isCompactOperator_comp_sub_one
    (T : E →L[𝕜] F) {S : F →L[𝕜] E} (hST : IsCompactOperator (S.comp T - 1 : E →L[𝕜] E)) :
    FiniteDimensional 𝕜 T.ker :=
  T.finiteDimensional_ker_of_compact_estimate hST
    (T.norm_le_opNorm_mul_norm_add_norm_comp_sub_one S)

omit [CompleteSpace E] in
/-- An operator with a right parametrix modulo compact operators has finite-codimensional range:
if `T ∘ S - 1` is compact then `F ⧸ range T` is finite dimensional. Between Banach spaces the
range is then closed by `ContinuousLinearMap.isClosed_range_of_finite_coker`. -/
theorem _root_.ContinuousLinearMap.cofg_range_of_isCompactOperator_comp_sub_one
    (T : E →L[𝕜] F) {S : F →L[𝕜] E} (hTS : IsCompactOperator (T.comp S - 1 : F →L[𝕜] F)) :
    T.range.CoFG := by
  have hrw : T.comp S = 1 + (T.comp S - 1) := by abel
  have hfred := isFredholm_one_add hTS
  rw [← hrw] at hfred
  -- The range of `T` contains the range of the Fredholm operator `T ∘ S`.
  have hrange : (T.comp S).range ≤ T.range := by
    rintro y ⟨z, rfl⟩
    exact ⟨S z, rfl⟩
  exact hfred.finite_coker.of_le hrange

/-- **Atkinson's theorem**, parametrix direction: an operator between Banach spaces with a
two-sided parametrix modulo compact operators is Fredholm. -/
theorem _root_.ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one
    (hST : IsCompactOperator (S.comp T - 1 : E →L[𝕜] E))
    (hTS : IsCompactOperator (T.comp S - 1 : F →L[𝕜] F)) :
    ContinuousLinearMap.IsFredholm T :=
  ContinuousLinearMap.IsFredholm.of_finite_ker_coker T
    (T.finiteDimensional_ker_of_isCompactOperator_comp_sub_one hST)
    (T.cofg_range_of_isCompactOperator_comp_sub_one hTS)

omit [CompleteSpace E] [CompleteSpace F] in
/-- A Fredholm operator has a two-sided parametrix modulo compact operators: any continuous
quasi-inverse, which inverts it modulo operators of finite rank, will do. -/
theorem _root_.ContinuousLinearMap.IsFredholm.exists_isCompactOperator_comp_sub_one
    (hT : ContinuousLinearMap.IsFredholm T) :
    ∃ S : F →L[𝕜] E, IsCompactOperator (S.comp T - 1 : E →L[𝕜] E) ∧
      IsCompactOperator (T.comp S - 1 : F →L[𝕜] F) := by
  have : LocallyCompactSpace 𝕜 := by
    let _i := IsRCLikeNormedField.rclike 𝕜
    infer_instance
  obtain ⟨S, hS⟩ := hT.exists_isQuasiInverse
  refine ⟨S, ?_, ?_⟩ <;> apply LinearMap.HasFiniteRange.isCompactOperator
  · simpa only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id] using
      LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hS.1
  · simpa only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id] using
      LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hS.2

/-- A compact perturbation of a Fredholm operator between Banach spaces is Fredholm: a
parametrix of `T` modulo compact operators is also one of `T + C`. -/
theorem _root_.ContinuousLinearMap.IsFredholm.add_of_isCompactOperator
    (hT : ContinuousLinearMap.IsFredholm T) (hC : IsCompactOperator C) :
    ContinuousLinearMap.IsFredholm (T + C) := by
  obtain ⟨S, hST, hTS⟩ := hT.exists_isCompactOperator_comp_sub_one
  refine .of_isCompactOperator_comp_sub_one (S := S) ?_ ?_
  · have hrw : S.comp (T + C) - 1 = (S.comp T - 1) + S.comp C := by
      rw [ContinuousLinearMap.comp_add]
      abel
    rw [hrw, FunLike.coe_add]
    exact hST.add (hC.clm_comp S)
  · have hrw : (T + C).comp S - 1 = (T.comp S - 1) + C.comp S := by
      rw [ContinuousLinearMap.add_comp]
      abel
    rw [hrw, FunLike.coe_add]
    exact hTS.add (hC.comp_clm S)

/-- A compact perturbation leaves the Fredholm index unchanged.

The scalar family `c ↦ T + c • C` is a continuous family of Fredholm operators over the
preconnected parameter space `𝕜`, so its index is constant; comparing `c = 0` with `c = 1` gives
the claim. -/
theorem _root_.ContinuousLinearMap.index_add_of_isCompactOperator
    (hT : ContinuousLinearMap.IsFredholm T)
    (hC : IsCompactOperator C) : ContinuousLinearMap.index (T + C) = ContinuousLinearMap.index T :=
      by
  let _i := IsRCLikeNormedField.rclike 𝕜
  have hpre : PreconnectedSpace 𝕜 :=
    ⟨(convex_univ : Convex ℝ (Set.univ : Set 𝕜)).isPreconnected⟩
  have hcont : Continuous fun c : 𝕜 => T + c • C := by fun_prop
  have hfred : ∀ c : 𝕜, ContinuousLinearMap.IsFredholm (T + c • C) := fun c =>
    hT.add_of_isCompactOperator (by simpa using hC.smul c)
  simpa using Continuous.index_eq_of_preconnectedSpace hcont hfred 1 0

end TauCeti

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

end ContinuousLinearMap

end
