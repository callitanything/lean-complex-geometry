/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/ContMDiff/ChartCutoff.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Topology.OpenPartialHomeomorph.Support

/-!
# Cutting a function off in a chart

Let `u` be a `C¹` real function on a manifold without boundary and `b` a smooth bump function on
the model space, centred at the chart image of a point `c`, whose closed support ball lies in the
target of the extended chart at `c`. The product `y ↦ b y * u ((extChartAt I c).symm y)` is then a
compactly supported `C¹` function on the model space, agreeing with the coordinate expression of
`u` where `b = 1`. This is the standard way to localize an estimate from the model space to a
manifold. This file records its regularity and the bound on its derivative.

Conversely, a compactly supported function on the model space whose support lies in the chart
target is the coordinate expression of a compactly supported function on the manifold, extended by
zero outside the chart. This is the standard way to transplant a test function from the model
space to a manifold.

## Main results

* `ContDiff.mul_comp_extChartAt_symm`: a `C^n` function supported in the chart target, times the
  coordinate expression of a `C^n` function, is `C^n`.
* `ContDiffBump.contDiff_mul_comp_extChartAt_symm`: the cut-off coordinate expression is `C¹`.
* `ContDiffBump.norm_fderiv_mul_comp_extChartAt_symm_le`: in the chart target its derivative is
  bounded by the derivative of the coordinate expression plus `G |u|`, where `G` bounds the
  derivative of the bump.
* `ContDiffBump.fderiv_mul_comp_extChartAt_symm_eq_zero`: its derivative vanishes outside the
  closed support ball of the bump.
* `OpenPartialHomeomorph.contMDiff_indicator_comp_extend_of_tsupport_subset`: for a chart `e` of
  the maximal atlas, a `C^n` function on the model space, read in the chart and extended by zero
  outside the chart source, is `C^n` when its support closes up inside the chart source.
* `OpenPartialHomeomorph.contMDiff_indicator_comp_extend`: the same for a `C^n` function on the
  model space with compact support in the target of the extended chart.
* `OpenPartialHomeomorph.exists_contMDiff_eq_comp_prodMap`: the same through the product of two
  charts, giving a compactly supported `C^n` function on a product of manifolds.
* `PartialDiffeomorph.contMDiff_indicator_comp`: the same through a partial diffeomorphism to
  another manifold, such as a chart to a vector space other than the model space; its support
  lies in the compact set `κ⁻¹ (supp w)`
  (`OpenPartialHomeomorph.isCompact_symm_image_tsupport_of_hasCompactSupport`).
* `TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq`: a `C^n` function on the model
  space with compact support in the chart target is the coordinate expression of a compactly
  supported `C^n` function on the manifold, and
  `TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_comp_symm_eq`, the same for a function
  read through a continuous linear equivalence with the model space.
* `TauCeti.Manifold.exists_contDiff_eq_comp_extChartAt_symm`: conversely, a `C^n` function
  (`n ≤ ∞`) on a finite-dimensional manifold without boundary supported in the chart preimage of a
  coordinate ball has a compactly supported `C^n` coordinate expression on the model space,
  supported in any larger concentric ball inside the chart target.
* `TauCeti.Manifold.exists_contMDiff_transplant`: a `C^n` nonnegative function on the model space
  supported in a compact subset of a coordinate ball transplants to a `C^n` nonnegative compactly
  supported function on the manifold supported in any prescribed set containing the chart
  preimage of the ball.
* `TauCeti.Manifold.exists_contMDiff_eq_comp_extChartAt`: a `C^n` map from the model space to a
  manifold that is constant outside a closed ball in the chart target is the coordinate expression
  of a `C^n` map on the manifold, constant off the chart domain.
-/

public section

open Function Metric Set
open scoped Manifold

namespace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞} {c : M} {u : M → ℝ}

end ContDiff

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {c : M} (b : ContDiffBump (extChartAt I c c)) {u : M → ℝ}

end ContDiffBump

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] {n : WithTop ℕ∞}
  {e : OpenPartialHomeomorph M H} {w : E → F}

omit [NormedSpace 𝕜 F] [ChartedSpace H M] in
/-- For a function `w` on the model space whose support is a compact subset of the target of the
extended chart `e.extend I`, the function equal to `w ∘ e.extend I` on the chart source and to `0`
elsewhere is supported in the chart preimage of the support of `w`. -/
theorem tsupport_indicator_comp_extend_subset (hwc : HasCompactSupport w)
    (hwe : tsupport w ⊆ (e.extend I).target) :
    tsupport (e.source.indicator (w ∘ e.extend I)) ⊆ (e.extend I).symm '' tsupport w := by
  refine closure_minimal (fun x hx ↦ ?_)
    (hwc.isCompact.image_of_continuousOn (e.continuousOn_extend_symm.mono hwe)).isClosed
  by_cases hxs : x ∈ e.source
  · rw [mem_support, indicator_of_mem hxs] at hx
    exact ⟨e.extend I x, subset_tsupport _ hx, e.extend_left_inv hxs⟩
  · exact absurd (indicator_of_notMem hxs _) hx

omit [T2Space M] in
/-- **Transplanting a function through an arbitrary chart.** For a chart `e` of the maximal `C^n`
atlas and a `C^n` function `w` on the model space, the function equal to `w ∘ e.extend I` on the
chart source and to `0` elsewhere is `C^n` as soon as its support closes up inside the chart
source. -/
theorem contMDiff_indicator_comp_extend_of_tsupport_subset (he : e ∈ IsManifold.maximalAtlas I n M)
    (hw : ContDiff 𝕜 n w) (hs : tsupport (e.source.indicator (w ∘ e.extend I)) ⊆ e.source) :
    ContMDiff I 𝓘(𝕜, F) n (e.source.indicator (w ∘ e.extend I)) := by
  refine contMDiff_of_tsupport fun x hx ↦ ?_
  -- On the chart source, the function is the coordinate expression `w ∘ e.extend I`.
  refine ContMDiffAt.congr_of_eventuallyEq (f := w ∘ e.extend I) ?_
    (Filter.eventually_of_mem (e.open_source.mem_nhds (hs hx)) fun z hz ↦ indicator_of_mem hz _)
  exact hw.contMDiff.contMDiffAt.comp _ (e.contMDiffAt_extend he (hs hx))

/-- **Transplanting a compactly supported function through an arbitrary chart.** For a chart `e`
of the maximal `C^n` atlas, and a `C^n` function `w` on the model space whose support is a compact
subset of the target of the extended chart `e.extend I`, the function equal to `w ∘ e.extend I` on
the chart source and to `0` elsewhere is `C^n`. -/
theorem contMDiff_indicator_comp_extend (he : e ∈ IsManifold.maximalAtlas I n M)
    (hw : ContDiff 𝕜 n w) (hwc : HasCompactSupport w) (hwe : tsupport w ⊆ (e.extend I).target) :
    ContMDiff I 𝓘(𝕜, F) n (e.source.indicator (w ∘ e.extend I)) :=
  contMDiff_indicator_comp_extend_of_tsupport_subset he hw
    ((tsupport_indicator_comp_extend_subset hwc hwe).trans (image_subset_iff.2 fun y hy ↦ by
      simpa only [e.extend_source, mem_preimage] using (e.extend I).map_target (hwe hy)))

end OpenPartialHomeomorph

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : WithTop ℕ∞} {κ : PartialDiffeomorph I J M N n} {w : N → F}

end PartialDiffeomorph

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

end TauCeti.Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

end TauCeti.Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : WithTop ℕ∞} [IsManifold I n M]

end TauCeti.Manifold

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [ProperSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : WithTop ℕ∞} [IsManifold I n M]

end TauCeti.Manifold
