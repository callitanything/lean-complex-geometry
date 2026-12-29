/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Function/LpSeminorm/AddMeasure.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Data.ENNReal.Inv

/-!
# Monotonicity and subadditivity of `eLpNorm` in the measure

For `1 ≤ p`, the `Lᵖ` seminorm is subadditive in the measure:
`eLpNorm f p (μ + ν) ≤ eLpNorm f p μ + eLpNorm f p ν`
(`MeasureTheory.eLpNorm_add_measure_le`). For `p < ∞` this is the inequality
`(a + b) ^ (1 / p) ≤ a ^ (1 / p) + b ^ (1 / p)`, and for `p = ∞` the essential supremum for
`μ + ν` is the maximum of the two essential suprema. Mathlib has the equality for `p = 1`
(`MeasureTheory.eLpNorm_one_add_measure`); for `p < 1` the inequality fails.

Restricting to a finite union of sets gives the form used to pass from local estimates to an
estimate on a set covered by finitely many pieces
(`MeasureTheory.eLpNorm_restrict_biUnion_finset_le`):
`eLpNorm f p (μ.restrict (⋃ i ∈ t, s i)) ≤ ∑ i ∈ t, eLpNorm f p (μ.restrict (s i))`.
No measurability of the sets is needed. The same bound holds on any set covered by finitely many
pieces (`MeasureTheory.eLpNorm_restrict_le_sum_of_subset_iUnion`), so a function in `Lᵖ` on each
piece is in `Lᵖ` on the covered set (`MeasureTheory.MemLp.restrict_of_subset_iUnion`). By
compactness, a function in `Lᵖ` on a neighbourhood within a compact set of each of its points is
in `Lᵖ` on the compact set (`IsCompact.memLp_restrict_of_forall_nhdsWithin`), and local estimates
`lpNorm f p (μ.restrict (s ∩ V)) ≤ C * N` near each point of a compact set containing `s` glue to
one estimate on `s` (`IsCompact.exists_forall_lpNorm_restrict_le_mul`), and likewise for `eLpNorm`
(`IsCompact.exists_forall_eLpNorm_restrict_le_mul`).
For a function in `Lᵖ` on each piece, the same subadditivity holds for the real-valued norm
`lpNorm` (`MeasureTheory.lpNorm_restrict_le_sum_of_subset_biUnion`).
On a countable union of sets the `L^∞` seminorm is the supremum of the `L^∞` seminorms on the
pieces (`MeasureTheory.eLpNorm_exponent_top_restrict_iUnion`).

Comparisons between two functions on each summand also pass to a countable sum of measures
(`MeasureTheory.eLpNorm_sum_measure_le_mul_of_forall_le`). Unlike subadditivity, this keeps the
constant unchanged and works at every exponent, including `∞`; it therefore glues estimates
on disjoint measurable pieces without a loss depending on the number of pieces.

For the real-valued norm `lpNorm`, monotonicity in the measure needs `f ∈ Lᵖ(μ)`, since
`lpNorm` is `0` off `Lᵖ` (`MeasureTheory.lpNorm_mono_measure`). In particular, if `ψ = 1` on `t`,
the `Lᵖ` norm of `f` on `t` is at most that of `ψ • f`
(`MeasureTheory.lpNorm_restrict_le_lpNorm_smul`).

## Main declarations

* `MeasureTheory.eLpNorm_sum_measure_le_mul_of_forall_le`: scaled comparisons pass to a countable
  sum of measures, with no loss in the constant.
* `MeasureTheory.lpNorm_mono_measure`: monotonicity of `lpNorm` in the measure.
* `MeasureTheory.lpNorm_restrict_le_lpNorm_smul`: comparing `lpNorm` across a cutoff.
* `MeasureTheory.eLpNorm_add_measure_le`: subadditivity in the measure.
* `MeasureTheory.eLpNorm_add_measure_rpow_le`: the `p`-th power of the `Lᵖ` seminorm is
  subadditive in the measure, at every `p : ℝ≥0∞` (a pseudometrizable codomain with an extended
  norm suffices).
* `MeasureTheory.eLpNorm_restrict_biUnion_finset_le`: subadditivity over a finite union.
* `MeasureTheory.eLpNorm_restrict_le_sum_of_subset_iUnion`: subadditivity over a finite cover.
* `MeasureTheory.eLpNorm_exponent_top_restrict_iUnion`: the `L^∞` seminorm over a countable union.
* `MeasureTheory.MemLp.restrict_of_subset_iUnion`: `Lᵖ` on each piece of a finite cover gives
  `Lᵖ` on the covered set.
* `MeasureTheory.lpNorm_restrict_le_sum_of_subset_biUnion`: subadditivity of `lpNorm` over a
  finite cover.
* `IsCompact.memLp_restrict_of_forall_nhdsWithin`: `Lᵖ` on a neighbourhood within a compact set
  of each of its points gives `Lᵖ` on the compact set.
* `IsCompact.exists_forall_lpNorm_restrict_le_mul`: local `Lᵖ` estimates near each point of a
  compact set glue to one estimate on any subset.
* `IsCompact.exists_forall_eLpNorm_restrict_le_mul`: the same for `eLpNorm`, without `Lᵖ`
  membership.
-/

public section

open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {α ε : Type*} {m : MeasurableSpace α} [TopologicalSpace ε] [ContinuousENorm ε]
  [TopologicalSpace.PseudoMetrizableSpace ε] {p : ℝ≥0∞} {μ ν : Measure α}

/-- **Subadditivity of `eLpNorm` in the measure.** For `1 ≤ p`,
`eLpNorm f p (μ + ν) ≤ eLpNorm f p μ + eLpNorm f p ν`. -/
theorem eLpNorm_add_measure_le (f : α → ε) (hp : 1 ≤ p) :
    eLpNorm f p (μ + ν) ≤ eLpNorm f p μ + eLpNorm f p ν := by
  by_cases hadd : AEStronglyMeasurable f (μ + ν)
  · have hfμ : AEStronglyMeasurable f μ := hadd.mono_measure (Measure.le_add_right le_rfl)
    have hfν : AEStronglyMeasurable f ν := hadd.mono_measure (Measure.le_add_left le_rfl)
    by_cases hp_top : p = ∞
    · subst hp_top
      rw [eLpNorm_exponent_top hadd, eLpNorm_exponent_top hfμ, eLpNorm_exponent_top hfν,
        eLpNormEssSup_add_measure]
      exact max_le_add_of_nonneg (by simp) (by simp)
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hadd,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hfμ,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hfν, lintegral_add_measure]
      exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity)
        (sub_nonneg.1 (ENNReal.one_sub_one_div_toReal_nonneg hp))
  · by_cases hfμ : AEStronglyMeasurable f μ
    · have hfν : ¬ AEStronglyMeasurable f ν := fun hfν => hadd (hfμ.add_measure hfν)
      simp [eLpNorm_of_not_aestronglyMeasurable, hadd, hfν]
    · simp [eLpNorm_of_not_aestronglyMeasurable, hadd, hfμ]

/-- **Subadditivity of `eLpNorm` over a finite union.** For `1 ≤ p`, the `Lᵖ` seminorm of `f`
on a finite union of sets is at most the sum of its `Lᵖ` seminorms on the pieces. The sets need
not be measurable or disjoint. -/
theorem eLpNorm_restrict_biUnion_finset_le {ι : Type*} (f : α → ε) (hp : 1 ≤ p) (t : Finset ι)
    (s : ι → Set α) :
    eLpNorm f p (μ.restrict (⋃ i ∈ t, s i)) ≤ ∑ i ∈ t, eLpNorm f p (μ.restrict (s i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    calc eLpNorm f p (μ.restrict (s a ∪ ⋃ i ∈ t, s i))
        ≤ eLpNorm f p (μ.restrict (s a) + μ.restrict (⋃ i ∈ t, s i)) :=
          eLpNorm_mono_measure _ (Measure.restrict_union_le _ _)
      _ ≤ eLpNorm f p (μ.restrict (s a)) + eLpNorm f p (μ.restrict (⋃ i ∈ t, s i)) :=
          eLpNorm_add_measure_le f hp
      _ ≤ _ := by gcongr

/-- **Subadditivity of `eLpNorm` over a finite cover.** For `1 ≤ p`, the `Lᵖ` seminorm of `f`
on a set covered by finitely many sets is at most the sum of its `Lᵖ` seminorms on the pieces. -/
theorem eLpNorm_restrict_le_sum_of_subset_iUnion {ι : Type*} [Fintype ι] (f : α → ε)
    (hp : 1 ≤ p) {s : Set α} {t : ι → Set α} (hs : s ⊆ ⋃ i, t i) :
    eLpNorm f p (μ.restrict s) ≤ ∑ i, eLpNorm f p (μ.restrict (t i)) := by
  refine (eLpNorm_mono_measure f (Measure.restrict_mono_set μ hs)).trans ?_
  simpa only [Finset.mem_univ, Set.iUnion_true] using
    eLpNorm_restrict_biUnion_finset_le (μ := μ) f hp Finset.univ t

/-- A function in `Lᵖ` on each of finitely many sets is in `Lᵖ` on every set they cover. -/
theorem MemLp.restrict_of_subset_iUnion {ι : Type*} [Finite ι] {f : α → ε} {s : Set α}
    {t : ι → Set α} (hs : s ⊆ ⋃ i, t i) (hf : ∀ i, MemLp f p (μ.restrict (t i))) :
    MemLp f p (μ.restrict s) := by
  have := Fintype.ofFinite ι
  refine MemLp.mono_measure (Measure.restrict_mono_set μ hs) ?_
  -- For `1 ≤ p` this is subadditivity of `eLpNorm`; below `1`, that of `∫⁻ ‖f‖ₑ ^ p`.
  rcases le_or_gt 1 p with hp | hp
  · exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
      ((eLpNorm_restrict_le_sum_of_subset_iUnion f hp subset_rfl).trans_lt
        (ENNReal.sum_lt_top.2 fun i _ => (hf i).eLpNorm_lt_top))
  have hm : AEStronglyMeasurable f (μ.restrict (⋃ i, t i)) :=
    aestronglyMeasurable_iUnion_iff.2 fun i => (hf i).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · refine memLp_zero_iff.2 ⟨hm, ?_⟩
    calc _ ≤ Measure.sum (fun i => μ.restrict (t i)) _ := 
        Measure.le_iff'.1 Measure.restrict_iUnion_le _
      _ = ∑ i, μ.restrict (t i) _ := by rw [Measure.sum_apply_of_countable, tsum_fintype]
      _ < ∞ := ENNReal.sum_lt_top.2 fun i _ => (memLp_zero_iff.1 (hf i)).2
  have hint := fun {ν : Measure α} (hν : AEStronglyMeasurable f ν) =>
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp.ne_top hν
  refine (memLp_iff_eLpNorm_of_ne_zero hp0).2 ((hint hm).2 ((lintegral_iUnion_le t _).trans_lt ?_))
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.2 fun i _ =>
    (hint (hf i).aestronglyMeasurable).1 (hf i).eLpNorm_lt_top

end MeasureTheory
