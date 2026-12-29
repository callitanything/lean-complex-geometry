/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Measure/Chart/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.ExtChartAt
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Support

/-!
# Measures read in the charts of a manifold

A measure `μ` on a manifold is read in the preferred chart at `x` as the pushforward by
`extChartAt I x` of `μ` restricted to the chart source. This file collects the basic facts about
these chart pushforwards, two estimates for measures on the model seen through a chart, and the
integral of a kernel read in a chart against a measure with a density in that chart.

It also integrates in an arbitrary chart `e : OpenPartialHomeomorph M E` in which `μ` reads as a
weighted measure `w(y) dν(y)` on the chart target: integrals over the chart source become weighted
integrals over the chart target, and functions supported in the preimage of a compact subset of
the target are integrable.

## Main results

* `TauCeti.map_restrict_extChartAt_source_apply_image`: the chart pushforward gives the chart
  image of a measurable subset of the source the measure of the subset.
* `TauCeti.setLIntegral_eq_setLIntegral_map_extChartAt`: lower integrals over a subset of a chart
  source are lower integrals in the chart against the chart pushforward, with no measurability
  assumption.
* `TauCeti.restrict_extChartAt_source_eq_of_map_eq`: two measures with the same chart pushforward
  agree on the chart source.
* `TauCeti.map_withDensity_restrict_extChartAt_source`: reweighting by a continuous function read
  in the chart multiplies a chart density by that function.
* `TauCeti.setIntegral_map_extChartAt`: the integral over a measurable subset `s` of a compact
  subset `K` of a chart source is the integral over the chart image of `K`, against the chart
  pushforward of the measure restricted to `s`, of the integrand read in the chart.
* `TauCeti.integral_eq_setIntegral_smul_extChartAt_symm`: the integral of a function supported in
  a chart source is the integral over the chart target of the function read in the chart, weighted
  by the chart density.
* `TauCeti.setIntegral_map_comap_withDensity_extChartAt`: integrals against a weighted coordinate
  measure carried to a chart source are weighted coordinate integrals.
* `TauCeti.measure_image_extChartAt_inter_source_pos`: the chart image of the part of an open set
  in the chart source has positive measure when that part is nonempty, even at boundary or corner
  points.
* `TauCeti.exists_isOpen_setLIntegral_image_extChartAt_lt_top`: a function continuous on the chart
  target has finite integral over the chart image of a small open neighbourhood of `x`.
* `TauCeti.integral_mul_eq_setIntegral_target`: if `μ` has the density `ρ` in a chart `e`,
  `K(x, y) = F(e x, e y)` on the product of the chart sources, `K` vanishes elsewhere, and `F(z, w)`
  vanishes for `w` outside a compact subset of the chart target, then
  `∫ K(x, y) u(y) dμ(y) = ∫_{e.target} ρ(w) F(e x, w) u(e⁻¹ w) dν(w)`.
* `OpenPartialHomeomorph.setIntegral_source_eq_setIntegral_target_smul`: for a measure that reads
  in a chart `e` as `w(y) dν(y)`, the integral over the chart source is computed in coordinates,
  `∫_{e.source} F dμ = ∫_{e.target} w(y) F(e⁻¹ y) dν(y)`.
* `OpenPartialHomeomorph.integral_eq_setIntegral_target_smul`: the same formula for the integral
  over `M` of a function continuous on the chart source and vanishing off it.
* `OpenPartialHomeomorph.integrable_of_support_subset_symm_image`: for such a measure, a function
  continuous on the chart source and supported in the preimage of a compact subset of the chart
  target is integrable.
* `OpenPartialHomeomorph.map_restrict_source_eq_map_comap`: the chart pushforward of a measure
  restricted to the chart source is the pushforward of its pullback to the source along the chart.
* `OpenPartialHomeomorph.aestronglyMeasurable_comp_symm_map_iff`: a function read in a chart is
  a.e.-strongly measurable for the chart pushforward exactly when it is on the chart source.
* `OpenPartialHomeomorph.integrable_comp_symm_map_iff`: a function read in a chart is integrable
  for the chart pushforward exactly when it is integrable on the chart source.
* `OpenPartialHomeomorph.aestronglyMeasurable_comp_symm_restrict_target` and
  `OpenPartialHomeomorph.integrableOn_target_smul_comp_symm`: for such a measure with a positive
  density, a function a.e.-strongly measurable, respectively integrable, on the chart source reads
  in the chart as an a.e.-strongly measurable function, respectively a weighted integrable function,
  on the chart target.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Manifold Topology

namespace TauCeti

section ExtChart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Measures on the model seen through a chart -/

/-- The chart image of the part of an open set `U` in the source of the preferred chart at `x`
has positive measure, when that part is nonempty, for every measure on the model that is positive
on nonempty open sets. This holds also at boundary or corner points, where the chart image need not
be open. -/
theorem measure_image_extChartAt_inter_source_pos {U : Set M} (hU : IsOpen U) {x : M}
    (hne : (U ∩ (extChartAt I x).source).Nonempty) (ν : Measure E) [ν.IsOpenPosMeasure] :
    0 < ν (extChartAt I x '' (U ∩ (extChartAt I x).source)) := by
  let e := extChartAt I x
  obtain ⟨z, hzU, hz⟩ := hne
  rw [inter_comm U, e.image_source_inter_eq', inter_comm]
  -- The chart image of `U ∩ e.source` contains `e z` in the closure of its interior.
  refine Measure.measure_pos_of_nonempty_interior _ (Nonempty.of_closure ⟨e z, ?_⟩)
  exact extChartAt_mem_closure_interior (I := I) (x₀ := x)
    (subset_closure (mem_interior_iff_mem_nhds.2 (hU.mem_nhds hzU))) hz

/-- A function continuous on the target of the preferred chart at `x` has finite integral, for a
measure on a finite-dimensional model that is finite on compact sets, over the chart image of a
small open neighbourhood of `x` in the chart source. -/
theorem exists_isOpen_setLIntegral_image_extChartAt_lt_top [FiniteDimensional ℝ E] {g : E → ℝ}
    {x : M} (hg : ContinuousOn g (extChartAt I x).target) (ν : Measure E)
    [IsFiniteMeasureOnCompacts ν] :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ (extChartAt I x).source ∧
      ∫⁻ y in extChartAt I x '' U, ENNReal.ofReal (g y) ∂ν < ∞ := by
  let e := extChartAt I x
  have hxe : x ∈ e.source := mem_extChartAt_source x
  -- Near `e x` in the model, the function stays below `g (e x) + 1`.
  let V := {y | g y < g (e x) + 1} ∩ Metric.ball (e x) 1
  have hV : V ∈ 𝓝[range I] (e x) := by
    refine Filter.inter_mem ?_ (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ one_pos))
    rw [← nhdsWithin_extChartAt_target_eq' hxe]
    exact (hg (e x) (e.map_source hxe)).eventually_lt_const (lt_add_one _)
  have hU : e.source ∩ e ⁻¹' V ∈ 𝓝 x := Filter.inter_mem (extChartAt_source_mem_nhds' hxe)
    (extChartAt_preimage_mem_nhds_of_mem_nhdsWithin hxe hV)
  refine ⟨interior (e.source ∩ e ⁻¹' V), isOpen_interior, mem_interior_iff_mem_nhds.2 hU,
    interior_subset.trans inter_subset_left, ?_⟩
  have himage : e '' interior (e.source ∩ e ⁻¹' V) ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact (interior_subset hz).2
  refine setLIntegral_lt_top_of_le_nnreal ?_ ⟨(g (e x) + 1).toNNReal, fun y hy ↦ ?_⟩
  · exact ((measure_mono (himage.trans inter_subset_right)).trans_lt measure_ball_lt_top).ne
  · exact ENNReal.ofReal_le_ofReal (himage hy).1.le

/-! ### Chart pushforwards of measures on the manifold -/

variable [MeasurableSpace M] [BorelSpace M] [BorelSpace E] {μ : Measure M}

/-- The pushforward of `μ` restricted to a chart source gives a measurable set of the model the
measure of its preimage in the chart source. -/
theorem map_restrict_extChartAt_source_apply (x : M) {A : Set E} (hA : MeasurableSet A) :
    (μ.restrict (extChartAt I x).source).map (extChartAt I x) A =
      μ ((extChartAt I x) ⁻¹' A ∩ (extChartAt I x).source) := by
  have hsrc : MeasurableSet (extChartAt I x).source := (isOpen_extChartAt_source x).measurableSet
  rw [Measure.map_apply_of_aemeasurable ((continuousOn_extChartAt x).aemeasurable hsrc) hA,
    Measure.restrict_apply' hsrc]

/-- The pushforward of `μ` restricted to a chart source gives the coordinate image of a measurable
subset of the source the measure that `μ` gives the subset. -/
theorem map_restrict_extChartAt_source_apply_image {x : M} {s : Set M} (hs : MeasurableSet s)
    (hsub : s ⊆ (extChartAt I x).source) :
    (μ.restrict (extChartAt I x).source).map (extChartAt I x) ((extChartAt I x) '' s) = μ s := by
  rw [map_restrict_extChartAt_source_apply x (hs.image_extChartAt x hsub),
    (extChartAt I x).injOn.preimage_image_inter hsub]

/-- **Integration in coordinates** against a weighted coordinate measure carried to a chart source:
pull `ν.withDensity ρ` back along the preferred chart at `x` and push it to `M`. Over a measurable
set `s`, the integral of `g` against this measure is the coordinate integral, over the image of
the part of `s` in the chart source, of `g` read in the chart weighted by `ρ`. No measurability or
integrability of `g` is needed. -/
theorem setIntegral_map_comap_withDensity_extChartAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (x : M) (ν : Measure E) {ρ : E → ℝ≥0∞} {s : Set M} (hs : MeasurableSet s)
    (hρ : AEMeasurable ρ (ν.restrict (extChartAt I x '' (s ∩ (extChartAt I x).source))))
    (hρ_top : ∀ᵐ y ∂ν.restrict (extChartAt I x '' (s ∩ (extChartAt I x).source)), ρ y < ∞)
    (g : M → F) :
    ∫ z in s, g z ∂((ν.withDensity ρ).comap
        ((extChartAt I x).source.domRestrict (extChartAt I x))).map Subtype.val =
      ∫ y in extChartAt I x '' (s ∩ (extChartAt I x).source),
        (ρ y).toReal • g ((extChartAt I x).symm y) ∂ν := by
  set e := extChartAt I x
  -- `measurableEmbedding_extChartAt_restrict` is stated for the Borel σ-algebra of `E`.
  have hR : MeasurableEmbedding (e.source.domRestrict e) := by
    obtain rfl : ‹MeasurableSpace E› = borel E := BorelSpace.measurable_eq
    exact measurableEmbedding_extChartAt_restrict x
  have hval : MeasurableEmbedding (Subtype.val : e.source → M) :=
    MeasurableEmbedding.subtypeVal (isOpen_extChartAt_source x).measurableSet
  have himage : e.source.domRestrict e '' (Subtype.val ⁻¹' s) = e '' (s ∩ e.source) :=
    image_domRestrict _ _ _
  have hA : MeasurableSet (e '' (s ∩ e.source)) := by
    rw [← himage]
    exact hR.measurableSet_image.mpr (hs.preimage measurable_subtypeVal)
  -- Read `g` on the chart source through the coordinate map `e`.
  have hg (μ : Measure e.source) : ∫ z, g z ∂μ =
      ∫ z, (fun y ↦ g (e.symm y)) (e.source.domRestrict e z) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      simp only [Set.domRestrict_apply, e.left_inv z.property])
  rw [hval.restrict_map, hval.integral_map, hR.restrict_comap, himage, hg]
  refine (hR.integral_map (fun y ↦ g (e.symm y))).symm.trans ?_
  rw [hR.map_comap, Measure.restrict_restrict hR.measurableSet_range,
    inter_eq_right.2 (himage ▸ image_subset_range _ _),
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hρ hρ_top _ hA]

end ExtChart

/-! ### Set integrals over a compact subset of a chart source -/

section CompactChart

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end CompactChart

/-! ### Integrals against a measure with a density in a chart -/

section ChartDensity

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] {μ : Measure M}
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {ν : Measure E}
  {e : OpenPartialHomeomorph M E}

end ChartDensity

end TauCeti

/-! ### Integrals read in a chart -/

namespace OpenPartialHomeomorph

variable {M E G : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {e : OpenPartialHomeomorph M E} {μ : Measure M} {ν : Measure E} {w : E → ℝ}

/-- **Integrals in a chart.** Let `μ` read in the chart `e` as the measure `w(y) dν(y)` on the
chart target, with `w` measurable and nonnegative there. A function `F` whose reading `F ∘ e⁻¹` is
measurable on the chart target has integral over the chart source
`∫_{e.source} F dμ = ∫_{e.target} w(y) F(e⁻¹ y) dν(y)`. -/
theorem setIntegral_source_eq_setIntegral_target_smul
    (hμ : (μ.restrict e.source).map e =
      (ν.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (w y))
    (hw : AEMeasurable w (ν.restrict e.target)) (hw0 : ∀ y ∈ e.target, 0 ≤ w y) {F : M → G}
    (hF : AEStronglyMeasurable (F ∘ e.symm) (ν.restrict e.target)) :
    ∫ x in e.source, F x ∂μ = ∫ y in e.target, w y • F (e.symm y) ∂ν := by
  have hsrc : MeasurableSet e.source := e.open_source.measurableSet
  have htgt : MeasurableSet e.target := e.open_target.measurableSet
  have he : AEMeasurable e (μ.restrict e.source) := e.continuousOn.aemeasurable hsrc
  rw [integral_congr_ae (g := fun x ↦ (F ∘ e.symm) (e x)) ((ae_restrict_mem hsrc).mono fun x hx ↦ by
      simp [e.left_inv hx]),
    ← integral_map he (hμ ▸ hF.mono_ac (withDensity_absolutelyContinuous _ _)), hμ,
    integral_withDensity_eq_integral_toReal_smul₀ (f := fun y ↦ ENNReal.ofReal (w y))
      hw.ennreal_ofReal (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun htgt fun y hy ↦ ?_
  simp [ENNReal.toReal_ofReal (hw0 y hy)]

section Borel

variable [BorelSpace M]

/-- The chart pushforward of `μ` restricted to the source of `e` is the pushforward, along the
restriction of `e` to its source, of `μ` pulled back to the source. -/
theorem map_restrict_source_eq_map_comap :
    (μ.restrict e.source).map e = (μ.comap Subtype.val).map (e.source.domRestrict e) := by
  have hsrc : MeasurableSet e.source := e.open_source.measurableSet
  ext A hA
  rw [Measure.map_apply_of_aemeasurable (e.continuousOn.aemeasurable hsrc) hA,
    Measure.restrict_apply' hsrc,
    e.isOpenEmbedding_restrict.measurableEmbedding.map_apply,
    (MeasurableEmbedding.subtypeVal hsrc).comap_apply]
  congr 1
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_image, Set.domRestrict_apply, Subtype.exists,
    exists_and_right, exists_eq_right]
  tauto

/-- A function read in a chart, `F ∘ e.symm`, is a.e.-strongly measurable for the chart pushforward
of `μ` exactly when `F` is for `μ` restricted to the chart source. -/
theorem aestronglyMeasurable_comp_symm_map_iff {G' : Type*} [TopologicalSpace G']
    {F : M → G'} :
    AEStronglyMeasurable (F ∘ e.symm) ((μ.restrict e.source).map e) ↔
      AEStronglyMeasurable F (μ.restrict e.source) := by
  have hsrc : MeasurableSet e.source := e.open_source.measurableSet
  rw [map_restrict_source_eq_map_comap,
    e.isOpenEmbedding_restrict.measurableEmbedding.aestronglyMeasurable_map_iff,
    ← map_comap_subtypeVal hsrc,
    (MeasurableEmbedding.subtypeVal hsrc).aestronglyMeasurable_map_iff]
  refine aestronglyMeasurable_congr (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [e.left_inv z.property]

/-- A function read in a chart, `F ∘ e.symm`, is integrable for the chart pushforward of `μ`
exactly when `F` is integrable for `μ` on the chart source. -/
theorem integrable_comp_symm_map_iff {G' : Type*} [NormedAddCommGroup G'] {F : M → G'} :
    Integrable (F ∘ e.symm) ((μ.restrict e.source).map e) ↔ IntegrableOn F e.source μ := by
  have hsrc : MeasurableSet e.source := e.open_source.measurableSet
  rw [map_restrict_source_eq_map_comap,
    e.isOpenEmbedding_restrict.measurableEmbedding.integrable_map_iff, IntegrableOn,
    ← map_comap_subtypeVal hsrc, (MeasurableEmbedding.subtypeVal hsrc).integrable_map_iff]
  refine integrable_congr (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [e.left_inv z.property]

/-- Let `μ` read in the chart `e` as the measure `w(y) dν(y)` on the chart target, with `w`
measurable and positive there. A function `F` which is a.e.-strongly measurable for `μ` restricted
to the chart source is read in the chart as a function a.e.-strongly measurable for `ν` on the
chart target. -/
theorem aestronglyMeasurable_comp_symm_restrict_target {G' : Type*} [TopologicalSpace G']
    (hμ : (μ.restrict e.source).map e =
      (ν.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (w y))
    (hw : AEMeasurable w (ν.restrict e.target)) (hw0 : ∀ y ∈ e.target, 0 < w y) {F : M → G'}
    (hF : AEStronglyMeasurable F (μ.restrict e.source)) :
    AEStronglyMeasurable (F ∘ e.symm) (ν.restrict e.target) := by
  refine (aestronglyMeasurable_comp_symm_map_iff.2 hF).mono_ac ?_
  rw [hμ]
  refine withDensity_absolutelyContinuous' hw.ennreal_ofReal ?_
  filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
  exact (ENNReal.ofReal_pos.2 (hw0 y hy)).ne'

/-- Let `μ` read in the chart `e` as the measure `w(y) dν(y)` on the chart target, with `w`
measurable and nonnegative there. A function `F` integrable for `μ` on the chart source is read
in the chart as the function `w • F ∘ e.symm`, integrable for `ν` on the chart target. -/
theorem integrableOn_target_smul_comp_symm
    (hμ : (μ.restrict e.source).map e =
      (ν.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (w y))
    (hw : AEMeasurable w (ν.restrict e.target)) (hw0 : ∀ y ∈ e.target, 0 ≤ w y) {F : M → G}
    (hF : IntegrableOn F e.source μ) :
    IntegrableOn (fun y ↦ w y • F (e.symm y)) e.target ν := by
  have hmap : Integrable (F ∘ e.symm) ((μ.restrict e.source).map e) :=
    integrable_comp_symm_map_iff.2 hF
  rw [hμ, integrable_withDensity_iff_integrable_smul₀' hw.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hmap
  refine hmap.congr ?_
  filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
  simp [ENNReal.toReal_ofReal (hw0 y hy)]

end Borel

end OpenPartialHomeomorph
