/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Function/LpSeminorm/Indicator.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# `Lʳ` seminorms of the pieces of a function

Let `J₁, …, J_N` be pairwise disjoint measurable sets and `1 ≤ r ≤ ∞`. The restrictions `1_{Jᵢ} g`
of a function `g` have `Lʳ` seminorms whose `ℓʳ` sum is at most `‖g‖_r`, so by Hölder's inequality
in `ℝᴺ` their plain sum satisfies

`∑ᵢ ‖1_{Jᵢ} g‖_r ≤ N^{1 - 1/r} ‖g‖_r`

(`TauCeti.sum_eLpNorm_indicator_le`). For `r = 1` this is additivity of the integral over disjoint
sets, and for `r = ∞` it is the bound of each piece by `‖g‖_∞`. Such sums arise when a function is
cut into many pieces of comparable size, as in the dyadic decompositions behind the Christ–Kiselev
lemma.

A function `f` in `Lᵖ(t ∩ s)` extends by zero off a measurable set `s` to a function in `Lᵖ(t)`
(`TauCeti.memLp_indicator_of_memLp_restrict_inter`), and its `Lᵖ(t)` seminorm is the `Lᵖ(s ∩ t)`
seminorm of `f` (`TauCeti.eLpNorm_indicator_restrict_eq_eLpNorm_restrict_inter`). A function
vanishing off `s` has the same `Lᵖ` seminorm as its indicator of `s`
(`TauCeti.eLpNorm_eq_eLpNorm_indicator_of_forall_notMem`). If `w` vanishes off a measurable set
`C` and is `ε`-close to `g` on `C`, then `‖w - g‖_p ≤ ε μ(C)^{1/p} + ‖1_{Cᶜ} g‖_p`
(`TauCeti.eLpNorm_sub_le_of_forall_mem`): the error splits into a uniform error on `C` and the
part of `g` that `w` does not see. In the other direction, a function with `K ≤ ‖f‖` almost
everywhere on a measurable set `s` of positive measure has `K μ(s)^{1/p} ≤ ‖f‖_p`, also for
`p = ∞` (`TauCeti.mul_rpow_le_eLpNorm_of_ae_le`).

Conversely, a bound `M` on the `Lᵖ` seminorms of the restrictions `1_{A k} f` to an exhausting
sequence of measurable sets bounds `‖f‖_p` (`TauCeti.eLpNorm_le_of_forall_eLpNorm_indicator_le`).

If `μ` is σ-finite on a sub-σ-algebra `m`, a function in `Lᵖ`, `p < ∞`, has arbitrarily small
`Lᵖ` seminorm off some `m`-measurable set of finite measure
(`MeasureTheory.MemLp.exists_eLpNorm_indicator_compl_lt_of_sigmaFinite_trim`). This is the
`m`-measurable form of Mathlib's `MeasureTheory.MemLp.exists_eLpNorm_indicator_compl_lt`. One
such set serves finitely many functions at once
(`MeasureTheory.exists_forall_eLpNorm_indicator_compl_lt_of_sigmaFinite_trim`).

For `1 ≤ p`, a product `v • a` approximated by `1_s ψ • b` has error at most the part of `v • a`
on `sᶜ`, the multiplier error `ψ • a - v • a`, and `‖1_s ψ‖_∞` times the error `a - b` on `s`
(`TauCeti.eLpNorm_smul_sub_indicator_smul_le`).
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

/-- **Exhaustion.** If the restrictions of `f` to measurable sets `A k` have `Lᵖ` seminorm at
most `M`, and almost every point where `f` does not vanish lies in `A k` for all large `k`, then
`‖f‖_p ≤ M`. -/
theorem eLpNorm_le_of_forall_eLpNorm_indicator_le {α E : Type*} [MeasurableSpace α]
    [SeminormedAddGroup E] {μ : Measure α} {p : ℝ≥0∞} {f : α → E}
    (hf : AEStronglyMeasurable f μ) {A : ℕ → Set α} (hA : ∀ k, MeasurableSet (A k)) {M : ℝ≥0∞}
    (hM : ∀ k, eLpNorm ((A k).indicator f) p μ ≤ M)
    (hmem : ∀ᵐ x ∂μ, f x ≠ 0 → ∀ᶠ k in atTop, x ∈ A k) : eLpNorm f p μ ≤ M := by
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun k ↦ (A k).indicator f)
    (Eventually.of_forall hM) (fun k ↦ hf.indicator (hA k)) hf ?_
  filter_upwards [hmem] with x hx
  refine tendsto_const_nhds.congr' ?_
  by_cases h0 : f x = 0
  · exact Eventually.of_forall fun k ↦
      ((Set.indicator_apply_eq_self (s := A k) (f := f)).2 fun _ ↦ h0).symm
  · filter_upwards [hx h0] with k hk
    rw [Set.indicator_of_mem hk]

end TauCeti
