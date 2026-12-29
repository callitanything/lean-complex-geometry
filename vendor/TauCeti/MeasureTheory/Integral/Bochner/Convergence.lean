/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Integral/Bochner/Convergence.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Convergence estimates for Bochner integrals

## `L¹` convergence

`L¹` convergence is often produced in the Bochner form `∫ ω, ‖f i ω - g ω‖ ∂μ → 0` but consumed
in the seminorm form `eLpNorm (f i - g) 1 μ → 0` (for instance by
`MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm`).

* `tendsto_eLpNorm_one_of_tendsto_integral_norm_sub` converts the former into the latter.
* `tendsto_lintegral_enorm_of_tendsto_integral_norm` converts the vanishing of the
  integrals of `‖f j‖` over sets `B j`, for `f j` eventually integrable on `B j`, into that
  of the lower Lebesgue integrals of `‖f j‖ₑ`.

The conversion is `MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm`, whose home is
`Mathlib.MeasureTheory.Integral.Bochner.Basic`, plus continuity of `ENNReal.ofReal` at `0`.

* `tendsto_integral_smul_of_tendsto_lintegral_enorm_sub` turns `L¹(s)` convergence into
  convergence of integrals against an almost everywhere bounded scalar multiplier vanishing
  almost everywhere outside `s`.
* `TendstoUniformlyOn.tendsto_setLIntegral_enorm_sub`: uniform convergence on a set of finite
  measure sends the lower integrals `∫⁻_s ‖f i - g‖ₑ` to `0`, which is `L¹` convergence on that set
  when the differences are almost everywhere strongly measurable.
* `TendstoUniformly.tendsto_integral_smul_of_integrable`: integrals against a fixed integrable
  weight `w` converge along any filter when scalar multipliers, in a space acting boundedly on the
  codomain of `w`, converge uniformly to `f`, with `f • w` integrable and the products `fs i • w`
  eventually almost everywhere strongly measurable.
* `tendsto_integral_smul_of_tendstoUniformlyOn`: integrals against a compactly supported weight,
  continuous on its support, pass to limits of maps, eventually continuous on the support of the
  weight, that converge uniformly on that support.
* `TendstoUniformlyOn.tendsto_setIntegral_of_continuousOn`: integrals over a compact measurable
  set pass to uniform limits of maps eventually continuous on that set.
* `norm_integral_smul_sub_integral_smul_le` and `norm_integral_smul_sub_le` bound the change of
  such an integral when the weight is perturbed uniformly on a finite-measure or compact set.

## Integrals against measures of small mass

* `tendsto_integral_of_tendsto_measureReal_univ`: integrals of functions eventually bounded by a
  common constant on a set `s` against finite measures carried by `s`, with total mass tending
  to zero, tend to zero.
* `tendsto_integral_of_tendsto_measureReal_univ_of_tendstoUniformlyOn`: the same for functions
  converging uniformly on a compact set `K` to a function continuous on `K`, against measures
  carried by `K`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Function Topology

namespace TauCeti.MeasureTheory

/-- If functions `fᵢ` with values in a space `𝕜` acting boundedly on the codomain `G` of `w`
converge uniformly to `f` along any filter, then `∫ fᵢ w → ∫ f w` for every integrable `w` such
that `f w` is integrable and `fun x => fᵢ x • w x` is eventually almost everywhere strongly
measurable along the filter. -/
theorem _root_.TendstoUniformly.tendsto_integral_smul_of_integrable {α ι 𝕜 G : Type*}
    [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [PseudoMetricSpace 𝕜] [Zero 𝕜] [SMul 𝕜 G] [IsBoundedSMul 𝕜 G] {l : Filter ι}
    {fs : ι → α → 𝕜} {f : α → 𝕜} {w : α → G} (hu : TendstoUniformly fs f l)
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable (fun x => fs i x • w x) μ) (hw : Integrable w μ)
    (hfw : Integrable (fun x => f x • w x) μ) :
    Tendsto (fun i => ∫ x, fs i x • w x ∂μ) l (𝓝 (∫ x, f x • w x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set I : ℝ := ∫ x, ‖w x‖ ∂μ
  have hδ0 : 0 < ε / (I + 1) := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.1 hu (ε / (I + 1)) hδ0, hmeas] with i hi hmi
  have hbound : ∀ x, ‖f x • w x - fs i x • w x‖ ≤ ε / (I + 1) * ‖w x‖ := fun x => by
    rw [← dist_eq_norm]
    have h := dist_pair_smul (f x) (fs i x) (w x)
    rw [dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hi x).le (norm_nonneg _))
  have hint : Integrable (fun x => fs i x • w x) μ :=
    integrable_of_norm_sub_le hmi hfw (hw.norm.const_mul _) (Eventually.of_forall hbound)
  rw [dist_eq_norm, ← integral_sub hint hfw]
  calc ‖∫ x, (fs i x • w x - f x • w x) ∂μ‖
      ≤ ∫ x, ε / (I + 1) * ‖w x‖ ∂μ :=
        norm_integral_le_of_norm_le (hw.norm.const_mul _) (Eventually.of_forall fun x => by
          rw [norm_sub_rev]
          exact hbound x)
    _ = ε / (I + 1) * I := integral_const_mul _ _
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

end TauCeti.MeasureTheory
