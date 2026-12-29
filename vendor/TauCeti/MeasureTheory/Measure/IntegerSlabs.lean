/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Measure/IntegerSlabs.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Function.Floor

/-!
# Measures of integer slabs

The measure of a null-measurable set is the sum of its measures in the integer slabs of
a measurable real-valued function (`TauCeti.measure_eq_tsum_inter_preimage_Ico`).
A function constant on each integer unit interval has Lebesgue integral equal to the sum
of its values at the integers (`TauCeti.lintegral_eq_tsum_intCast_of_constant_on_Ico`).
For any set function, this gives a sum over integer superlevel sets
(`TauCeti.lintegral_setOf_lt_intCast_eq_tsum`).

On `(0, ∞)` the cells are `(m, m + 1]` for `m : ℕ`, the sets where `⌈x⌉₊ = m + 1`
(`TauCeti.mem_Ioc_natCast_iff_ceil_eq`): an integral over `(0, ∞)` is the sum of the integrals
over these cells (`TauCeti.setLIntegral_Ioi_eq_tsum_Ioc`), and also the sum of the integrals over
the cells `[m, m + 1)` (`TauCeti.setLIntegral_Ioi_eq_tsum_Ico`). The step function
`TauCeti.stepOfSeq a` of a sequence `a` equals `a m` on `(m, m + 1]` and `a 0` on `(-∞, 0]`, and
`∫₀^∞ g (stepOfSeq a x) dx = ∑ₘ g (a m)` (`TauCeti.setLIntegral_Ioi_stepOfSeq`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The measure of `T` is the sum of the measures of its slices `m ≤ f x < m + 1`, for
`m ∈ ℤ`. -/
theorem measure_eq_tsum_inter_preimage_Ico {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Measurable f) {T : Set α} (hT : NullMeasurableSet T μ) :
    μ T = ∑' m : ℤ, μ (T ∩ f ⁻¹' Ico (m : ℝ) (m + 1)) := by
  rw [← measure_iUnion₀, ← inter_iUnion, ← preimage_iUnion, iUnion_Ico_intCast ℝ, preimage_univ,
    inter_univ]
  · exact fun m m' h ↦ ((pairwise_disjoint_Ico_intCast ℝ h).preimage f).aedisjoint.mono
      inter_subset_right inter_subset_right
  · exact fun m ↦ hT.inter ((hf measurableSet_Ico).nullMeasurableSet)

end TauCeti
