/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Function/Lp/Translation.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Calculus.SegmentIncrement
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.Basic.ENNReal.Real
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.MetricSpace.HolderNorm
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# The `Lᵖ` translation estimate

This file develops continuous translation of `Lᵖ` functions on a space with continuous addition
carrying a right-invariant measure, translation equivalences on additive groups, and the
quantitative translation estimate for `C¹` functions on a real normed space:

`‖u(· + h) - u‖_p ≤ ‖h‖ ‖Du‖_p`.

Translation of `Lᵖ` classes is a linear isometric equivalence, it is an action of the additive
group, and for `1 ≤ p < ∞` it is strongly continuous. The translation increments of any `Lᵖ`
function tend to zero for every `p < ∞`, including the quasi-normed range `p < 1`, by density of
simple functions. The translation estimate is the quantitative form of this continuity
for a `C¹` function, and needs no integrability of the function itself.

## Main declarations

* `MeasureTheory.Lp.continuous_compMeasurePreserving_add_right`: strong continuity of translation
  of `Lᵖ` classes for `p < ∞`.
* `MeasureTheory.Measure.translateLp`: translation by a group element as a linear
  isometric equivalence of `Lᵖ`.
* `MeasureTheory.Measure.coeFn_translateLp`, `MeasureTheory.MemLp.coeFn_translateLp_toLp`:
  translation is almost everywhere precomposition by addition.
* `MeasureTheory.Measure.coeFn_translateLp_ae_eq`: translates of almost everywhere equal
  functions are almost everywhere equal, also between different exponents.
* `MeasureTheory.MemLp.restrict_Ici_indicator_comp_sub`: the translate
  `u ↦ f(u - t₀) 1_{u ≥ t₀}`, for `t₀ ≥ 0`, of a function in `Lᵖ` on `[0, ∞)` is again in `Lᵖ` on
  `[0, ∞)`.
* `ContinuousLinearMap.compLpL_translateLp`: translation commutes with postcomposition by a
  continuous linear map.
* `MeasureTheory.Measure.translateLp_zero`, `MeasureTheory.Measure.translateLp_symm`,
  `MeasureTheory.Measure.translateLp_add`: translation is an action of the additive group.
* `MeasureTheory.Measure.integral_translateLp`: change of variables in a pairing with a translated
  `Lᵖ` class.
* `MeasureTheory.Measure.continuous_translateLp`: strong continuity of `translateLp` for `p < ∞`.
* `TauCeti.integrable_smul_translateLp`: for `p < ∞`, the translates of an `Lᵖ` function weighted
  by an integrable kernel form a Bochner-integrable `Lᵖ`-valued function.
* `MeasureTheory.Measure.tendsto_translateLp_of_tendsto`: translates of convergent `Lᵖ` classes
  by vanishing translations converge to the same limit.
* `MeasureTheory.Measure.enorm_translateLp_sub`: identifies the norm of an `Lᵖ` translation
  increment with its pointwise `eLpNorm`.
* `MeasureTheory.Measure.setLIntegral_eNorm_translateLp_sub_ne_top`,
  `MeasureTheory.Measure.lintegral_eNorm_mul_eLpNorm_sub_le`,
  `MeasureTheory.Measure.toReal_setLIntegral_eNorm_translateLp_sub`: integrals of the translation
  increments over a set: they are finite over a set of finite measure, they bound the increments
  integrated against a bounded kernel supported in the set, and over a ball they are a multiple of
  the average increment.
* `MeasureTheory.MemLp.comp_add_right_restrict_of_mapsTo`: translation preserves `Lᵖ` on a smaller
  domain whose translate stays in the original domain.
* `Filter.EventuallyEq.comp_add_right_restrict_of_mapsTo`: the same for almost everywhere
  equality.
* `MeasureTheory.tendsto_eLpNorm_indicator_const_comp_add_sub`: translation increments of the
  indicator of a set of finite measure tend to zero, for every `p < ∞`.
* `MeasureTheory.MemLp.tendsto_eLpNorm_comp_add_sub`: translation increments of an `Lᵖ` function
  tend to zero, for every `p < ∞`.
* `MeasureTheory.MemLp.tendsto_eLpNorm_comp_add_restrict_closedBall`: translates escaping to
  infinity tend to zero in `Lᵖ` on every ball, for `p < ∞`.
* `MeasureTheory.MemLp.ae_eq_zero_of_tendsto_eLpNorm_comp_add_sub`: translates of a nonzero `Lᵖ`
  function escaping to infinity have no `Lᵖ` limit, for `0 < p < ∞`.
* `MeasureTheory.eLpNorm_comp_add_right`, `MeasureTheory.eLpNorm_comp_sub_right`: translation
  invariance of the `Lᵖ` seminorm.
* `MeasureTheory.Measure.eLpNorm_translateLp`: translation of an `Lᵖ` class preserves its
  `Lᵠ` seminorm for every exponent `q`.
* `MeasureTheory.eLpNorm_comp_add_sub_le_two_mul`: a translation increment is at most twice the
  function.
* `TauCeti.eLpNorm_sum_comp_add_le`: a sum of translates `∑_{i ∈ s} g(· + v i)` has `Lᵖ` seminorm
  at most `N ^ (1/p - 1)₊ #s ‖g‖_p`, where `N` is the number of distinct shifts.
* `ContDiff.setLIntegral_enorm_comp_add_sub_rpow_le`,
  `ContDiff.eLpNorm_comp_add_sub_le_eLpNorm_fderiv_apply`: the local translation estimate,
  bounding the increment on a set `K` by the directional derivative on a set containing the
  segments `[x, x + h]`, `x ∈ K`.
* `ContDiff.lintegral_enorm_comp_add_sub_rpow_le`,
  `ContDiff.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv`: the global translation estimate.
* `ContDiff.tendsto_eLpNorm_comp_add_sub`: continuity of translation in `Lᵖ` for a `C¹` function
  with `Lᵖ` derivative.
* `ContDiff.eLpNorm_comp_add_add_sub_sub_le_mul_eLpNorm_fderiv_fderiv`: the second-order
  translation estimate, bounding a mixed second difference by the second derivative.
* `HasCompactSupport.tendsto_eLpNorm_inv_smul_comp_add_smul_sub_sub_fderiv`: difference quotients
  of a compactly supported `C¹` function converge in `Lᵖ` to its directional derivative.
* `LipschitzWith.eLpNorm_comp_add_sub_le`, `LipschitzWith.eLpNorm_inv_smul_comp_add_smul_sub_le`:
  the translation increments and difference quotients of a Lipschitz function are bounded in every
  `Lᵖ` by the measure of its support.

## References

H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
Proposition 9.3; L. C. Evans, *Partial Differential Equations*, Chapter 5.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal symmDiff

namespace MeasureTheory

namespace Lp

variable {E F : Type*} [Add E] [MeasurableSpace E] [TopologicalSpace E] [ContinuousAdd E]
  [BorelSpace E] [R1Space E] [NormedAddCommGroup F] {mu : Measure E} [mu.IsAddRightInvariant]
  [mu.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure mu] {p : ℝ≥0∞} [Fact (1 ≤ p)]

end Lp

namespace Measure

section LpTranslation

variable {E F : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E} [mu.IsAddRightInvariant]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

end LpTranslation

end Measure

namespace MemLp

section

variable {E F : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E] {mu : Measure E}
  [mu.IsAddRightInvariant] {p : ℝ≥0∞}

end

variable {E F : Type*} [AddZeroClass E] [MeasurableSpace E] {mu : Measure E}
  [mu.IsAddRightInvariant] {p : ℝ≥0∞}

section Escape

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [MeasurableAdd E] {mu : Measure E} [mu.IsAddRightInvariant] [NormedAddCommGroup F]
  {p : ℝ≥0∞} {ι : Type*} {l : Filter ι} {f : E → F} {h : ι → E}

end Escape

end MemLp

end MeasureTheory

namespace TauCeti

end TauCeti

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F}

/-- **The powered segment estimate in the direction of the increment.** For a `C¹` function and
`r ≥ 1`, the `r`-th power of `‖u(x + h) - u(x)‖` is bounded by the integral along `[x, x + h]`
of the `r`-th power of the directional derivative `Du · h`. -/
theorem ContDiff.enorm_sub_rpow_le_lintegral_fderiv_apply (hu : ContDiff ℝ 1 u)
    {r : ℝ} (hr : 1 ≤ r) (x h : E) :
    ‖u (x + h) - u x‖ₑ ^ r ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ ^ r := by
  have hr0 : (0 : ℝ) < r := one_pos.trans_le hr
  have huniv : (volume.restrict (Icc (0 : ℝ) 1)) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    simp
  have hsegment := TauCeti.enorm_sub_le_lintegral_enorm_fderiv_apply x h
    (fun t _ => (hu.differentiable one_ne_zero) (x + t • h))
  -- Jensen's inequality costs no measure factor because `Icc 0 1` has volume one.
  calc ‖u (x + h) - u x‖ₑ ^ r
      ≤ (∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ) ^ r :=
        ENNReal.rpow_le_rpow hsegment hr0.le
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ ^ r := by
        simpa [huniv] using TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
          (μ := volume.restrict (Icc (0 : ℝ) 1)) (u := fun t : ℝ => ‖fderiv ℝ u (x + t • h) h‖ₑ) hr

end Calculus

section Translation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E} [SFinite mu] [mu.IsAddRightInvariant]
  {u : E → F}

/-- **The local translation estimate in `∫⁻` form**: for a `C¹` function and `1 ≤ r`, if every
segment `[x, x + h]` starting in `K` lies in the measurable set `T`, then

`∫_K ‖u(x + h) - u(x)‖ ^ r dx ≤ ∫_T ‖Du(x) h‖ ^ r dx`.

Only the directional derivative `Du · h` enters, and only on `T`. -/
theorem ContDiff.setLIntegral_enorm_comp_add_sub_rpow_le (hu : ContDiff ℝ 1 u) {r : ℝ}
    (hr : 1 ≤ r) (h : E) {K T : Set E} (hT : MeasurableSet T)
    (hKT : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ T) :
    ∫⁻ x in K, ‖u (x + h) - u x‖ₑ ^ r ∂mu ≤ ∫⁻ x in T, ‖fderiv ℝ u x h‖ₑ ^ r ∂mu := by
  -- Cut the derivative off to `T` before exchanging the integrals over `x` and the segment.
  set g : E → ℝ≥0∞ := T.indicator fun y => ‖fderiv ℝ u y h‖ₑ ^ r
  have hg : Measurable g :=
    (ENNReal.continuous_rpow_const.comp (((hu.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).eNorm)).measurable.indicator hT
  have hjoint : Measurable fun z : E × ℝ => g (z.1 + z.2 • h) :=
    hg.comp (by fun_prop : Continuous fun z : E × ℝ => z.1 + z.2 • h).measurable
  calc ∫⁻ x in K, ‖u (x + h) - u x‖ₑ ^ r ∂mu
      ≤ ∫⁻ x in K, (∫⁻ t in Icc (0 : ℝ) 1, g (x + t • h)) ∂mu := by
        refine setLIntegral_mono hjoint.lintegral_prod_right' fun x hx => ?_
        refine (hu.enorm_sub_rpow_le_lintegral_fderiv_apply hr x h).trans
          (setLIntegral_mono' measurableSet_Icc fun t ht => ?_)
        simp [g, indicator_of_mem (hKT x hx t ht)]
    _ ≤ ∫⁻ x, (∫⁻ t in Icc (0 : ℝ) 1, g (x + t • h)) ∂mu := setLIntegral_le_lintegral _ _
    _ = ∫⁻ t in Icc (0 : ℝ) 1, (∫⁻ x, g (x + t • h) ∂mu) :=
        lintegral_lintegral_swap hjoint.aemeasurable
    _ = ∫⁻ x in T, ‖fderiv ℝ u x h‖ₑ ^ r ∂mu := by
        rw [setLIntegral_congr_fun measurableSet_Icc fun t _ =>
          lintegral_add_right_eq_self g (t • h), lintegral_const, Measure.restrict_apply_univ,
          Real.volume_Icc, lintegral_indicator hT]
        simp

end Translation
