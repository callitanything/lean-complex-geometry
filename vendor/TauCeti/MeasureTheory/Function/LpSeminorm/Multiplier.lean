/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Function/LpSeminorm/Multiplier.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable

/-!
# Essential bounds from multiplier estimates

Multiplication by a function `φ` with `‖φ‖ ≤ C` almost everywhere increases `Lᵖ` seminorms by
at most a factor `C` (`MeasureTheory.eLpNorm_smul_le_of_ae_norm_le`). Dually, multiplication by
a function with `R ≤ ‖φ‖` almost everywhere on the support of `f` increases the `Lᵖ` seminorm of
`f` by at least a factor `R` (`MeasureTheory.ofReal_mul_eLpNorm_le_eLpNorm_smul`).

Conversely, if multiplication by a function `a` increases `Lᵖ` norms by at most a factor `C`, for
some exponent `p ≠ 0`, then `a` is essentially bounded by `C`. This file proves two forms of
this multiplier criterion on a sigma-finite measure space:

* `MeasureTheory.eLpNorm_top_le_of_forall_eLpNorm_indicator_le`: it suffices to test the
  estimate on indicators of sets of finite measure, that is, to know
  `‖a 𝟙_s‖_p ≤ C μ(s) ^ (1 / p)` for all such sets `s` (read as `‖a 𝟙_s‖_∞ ≤ C` when `p = ∞`);
* `MeasureTheory.eLpNorm_top_le_of_dense_of_eLpNorm_mul_le`: it suffices to test the estimate
  `‖a f‖_p ≤ C ‖f‖_p` on a dense set of functions `f` in `Lᵖ`, for `1 ≤ p ≤ ∞`.

No integrability of `a` is assumed beyond almost-everywhere strong measurability, and in the
second form not even that: when `C < ∞` it follows from the estimate. In the second form, an
indicator is approximated in `Lᵖ` by test functions, a subsequence converges almost everywhere,
and Fatou's lemma for `Lᵖ` seminorms passes the estimate to the indicator.

A typical application is to trigonometric polynomials on the circle: a function whose
multiplication operator is bounded on trigonometric polynomials in `L²` is essentially bounded.
This identifies the operators on circle `L²` commuting with the bilateral shift as the
multiplication operators by essentially bounded symbols.
-/

public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

/-- **Multiplier criterion, indicator form.** On a sigma-finite measure space, if for some
exponent `p ≠ 0` every set `s` of finite measure satisfies `‖a 𝟙_s‖_p ≤ C μ(s) ^ (1 / p)`,
then `a` is essentially bounded by `C`. For `p = ∞` the hypothesis reads `‖a 𝟙_s‖_∞ ≤ C`. -/
theorem eLpNorm_top_le_of_forall_eLpNorm_indicator_le {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] [SigmaFinite μ] {a : α → ε} (ha : AEStronglyMeasurable a μ)
    (hp : p ≠ 0) {C : ℝ≥0∞}
    (h : ∀ s, MeasurableSet s → μ s < ∞ →
      eLpNorm (s.indicator a) p μ ≤ C * μ s ^ (1 / p.toReal)) :
    eLpNorm a ∞ μ ≤ C := by
  rw [eLpNorm_exponent_top ha]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  rcases eq_or_ne p ∞ with rfl | hp_top
  · -- For `p = ∞`, the hypothesis bounds `‖a‖ₑ` almost everywhere on each set of finite measure.
    refine ae_of_forall_measure_lt_top_ae_restrict _ fun s hs hμs ↦ ?_
    have hs' : eLpNormEssSup a (μ.restrict s) ≤ C := by
      simpa [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
        eLpNorm_exponent_top ha.restrict] using h s hs hμs
    filter_upwards [ae_le_eLpNormEssSup (f := a) (μ := μ.restrict s)] with x hx
    exact hx.trans hs'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
  -- Integrating `‖a‖ₑ ^ p` over each set of finite measure compares it with the constant `C ^ p`.
  have hle : (fun x ↦ ‖a x‖ₑ ^ p.toReal) ≤ᵐ[μ] fun _ ↦ C ^ p.toReal := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ (ha.eNorm.pow_const _)
      fun s hs hμs ↦ ?_
    have hs' := h s hs hμs
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp_top ha.restrict] at hs'
    rw [setLIntegral_const]
    calc ∫⁻ x in s, ‖a x‖ₑ ^ p.toReal ∂μ
        = ((∫⁻ x in s, ‖a x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)) ^ p.toReal := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      _ ≤ (C * μ s ^ (1 / p.toReal)) ^ p.toReal := by gcongr
      _ = C ^ p.toReal * μ s := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  filter_upwards [hle] with x hx
  exact (ENNReal.rpow_le_rpow_iff hp_pos).1 hx

variable {𝕜 : Type*} [NormedRing 𝕜] [NormOneClass 𝕜]

end MeasureTheory
