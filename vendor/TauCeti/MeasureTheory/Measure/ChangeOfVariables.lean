/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Measure/ChangeOfVariables.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Densities of pushforwards under an injective change of variables

Let `ρ` and `σ` be measures on `X` and `Y`, `S` a measurable set in `X`, `T : X → Y` a map and
`J : X → ℝ≥0∞` a *Jacobian* for `T` on `S`, in the sense of the change of variables identity

  `σ.withDensity g (T '' s) = ∫⁻ x in s, J x * g (T x) ∂ρ`

for every measurable `s ⊆ S` and every `g`. Beyond measurability of `T` (only almost everywhere
with respect to `μ` restricted to `S`, except for the integral formula), nothing else about `T` is
assumed: the identity is the abstract output of a change of variables formula such as Mathlib's
`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul` (where `X = Y` and `ρ = σ`), and
this file derives the consequences for pushforwards of measures `μ` restricted to `S`.

* If `J` is almost everywhere measurable and almost nowhere zero on `S`, then `T` pushes `μ ≪ ρ`
  restricted to `S` to a measure absolutely continuous with respect to `σ`.
* If `T` is injective on `S`, maps measurable subsets of `S` to measurable sets, and pushes `μ`
  restricted to `S` to a measure `T₊ (μ|S) ≪ σ` with a Lebesgue decomposition with respect to `σ`
  (as when `μ` is s-finite and `σ` σ-finite), then the Jacobian equation holds as an identity
  of measures: `μ|S = ρ.withDensity (S.indicator fun x => J x * d(T₊ (μ|S))/dσ (T x))`. When `ρ`
  is σ-finite, `μ` has a Lebesgue decomposition with respect to `ρ` and this density is almost
  everywhere measurable, it follows that
  `dμ/dρ (x) = J x * d(T₊ (μ|S))/dσ (T x)` for `ρ`-almost every `x ∈ S`; the identity says
  nothing about `J` on `ρ`-null sets.
* If moreover `T` is measurable, `ρ` and `σ` are σ-finite, `μ` has a Lebesgue decomposition with
  respect to `ρ`, and `J` is almost everywhere measurable on `S` (it is then almost everywhere
  finite there), integrals of a function `Φ` with `Φ 0 = 0` of the
  density of the pushforward are integrals over `S`:
  `∫ Φ (d(T₊ (μ|S))/dσ) dσ = ∫_S J x * Φ (dμ/dρ (x) / J x) dρ`.
* If `T` is measurable on `S` and each measurable `s ⊆ S` has image of `σ`-measure
  `∫⁻ x in s, J x ∂ρ`, then `T` pushes `ρ` restricted to `S` with density `J` forward to `σ`
  restricted to `T '' S`. When moreover `T` restricts to a measurable embedding of `S` and `J` is
  almost everywhere measurable and finite on `S`, lower integrals, integrability and Bochner
  integrals over `T '' S` against `σ` are computed on `S` against `ρ` weighted by `J`, for
  arbitrary integrands.

## Main statements

* `MeasureTheory.Measure.map_restrict_absolutelyContinuous_of_withDensity_image_eq`: the
  pushforward of an absolutely continuous measure is absolutely continuous;
* `MeasureTheory.Measure.restrict_eq_withDensity_indicator_rnDeriv_map_restrict`: the Jacobian
  equation, as an identity of measures;
* `MeasureTheory.Measure.lintegral_comp_rnDeriv_map_restrict`: integrals of functions of the
  density of the pushforward, as integrals over the source;
* `MeasureTheory.Measure.map_withDensity_eq_restrict_image`: the pushforward of the weighted
  source measure, from the measures of images of measurable subsets;
* `MeasureTheory.Measure.map_domRestrict_comap_withDensity`: the same pushforward, written with
  the subtype pullback of the weighted measure and the restriction of the map;
* `MeasureTheory.setLIntegral_image_eq_of_map_withDensity`,
  `MeasureTheory.integrableOn_image_iff_of_map_withDensity`,
  `MeasureTheory.setIntegral_image_eq_of_map_withDensity`: lower integrals, integrability and
  Bochner integrals over the image, as weighted quantities on the source.
-/

public section

namespace MeasureTheory.Measure

open Set
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure X) (σ : Measure Y)

/-- If `T` is measurable on a measurable set `S` and every measurable `s ⊆ S` has image of
`σ`-measure `∫⁻ x in s, J x ∂ρ`, then `T` pushes `ρ` restricted to `S` with density `J` forward to
`σ` restricted to `T '' S`. -/
theorem map_withDensity_eq_restrict_image {T : X → Y} {S : Set X} {J : X → ℝ≥0∞}
    (hSm : MeasurableSet S) (hT : Measurable (S.domRestrict T))
    (hcov : ∀ s, MeasurableSet s → s ⊆ S → σ (T '' s) = ∫⁻ x in s, J x ∂ρ) :
    ((ρ.restrict S).withDensity J).map T = σ.restrict (T '' S) := by
  have hTa : AEMeasurable T ((ρ.restrict S).withDensity J) :=
    ((aemeasurable_restrict_iff_comap_subtype hSm).2 hT.aemeasurable).mono_ac
      (withDensity_absolutelyContinuous _ _)
  ext A hA
  have hpre : MeasurableSet (T ⁻¹' A ∩ S) := by
    have hTA := hT hA
    rw [Set.domRestrict_eq, Set.preimage_comp] at hTA
    rw [inter_comm, ← Subtype.image_preimage_coe]
    exact hSm.subtype_image hTA
  rw [map_apply_of_aemeasurable hTa hA, ← restrict_withDensity hSm, restrict_apply' hSm,
    withDensity_apply _ hpre, restrict_apply hA, ← image_preimage_inter]
  exact (hcov _ hpre inter_subset_right).symm

end MeasureTheory.Measure

namespace MeasureTheory

open Set
open scoped ENNReal

variable {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {ρ : Measure X} {σ : Measure Y} {T : X → Y} {S : Set X} {J : X → ℝ≥0∞}

/-- For a map `T` measurable on a measurable set `S`, pushing the subtype pullback of `ρ` with
density `J` forward along `S.domRestrict T` is pushing `ρ` restricted to `S` with density `J`
forward along `T`. -/
theorem Measure.map_domRestrict_comap_withDensity (J : X → ℝ≥0∞) (hSm : MeasurableSet S)
    (hT : Measurable (S.domRestrict T)) :
    ((ρ.withDensity J).comap ((↑) : S → X)).map (S.domRestrict T) =
      ((ρ.restrict S).withDensity J).map T := by
  rw [Measure.map_domRestrict_comap_subtypeVal _ hSm
    ((aemeasurable_restrict_iff_comap_subtype hSm).2 hT.aemeasurable), restrict_withDensity hSm]

/-- Under the hypotheses of `setLIntegral_image_eq_of_map_withDensity`, Bochner integrals over
`T '' S` against `σ` are integrals over `S` against `ρ` weighted by `J`. The integrand need not be
measurable or integrable. -/
theorem setIntegral_image_eq_of_map_withDensity (hSm : MeasurableSet S)
    (hT : MeasurableEmbedding (S.domRestrict T)) (hJ : AEMeasurable J (ρ.restrict S))
    (hJ_lt : ∀ᵐ x ∂ρ.restrict S, J x < ∞)
    (hmap : ((ρ.restrict S).withDensity J).map T = σ.restrict (T '' S)) (g : Y → G) :
    ∫ y in T '' S, g y ∂σ = ∫ x in S, (J x).toReal • g (T x) ∂ρ := by
  rw [← hmap, ← Measure.map_domRestrict_comap_withDensity J hSm hT.measurable, hT.integral_map]
  simp only [Set.domRestrict_apply]
  exact (integral_subtype_comap hSm fun x ↦ g (T x)).trans
    (setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hJ hJ_lt _ hSm)

end MeasureTheory
