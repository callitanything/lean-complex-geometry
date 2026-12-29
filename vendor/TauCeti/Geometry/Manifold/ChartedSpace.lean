/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/ChartedSpace.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Perfect
public import Mathlib.Basic.Countable.Small
import TauCeti.Topology.OpenPartialHomeomorph.Continuity

/-!
# Transporting local statements through charts

A function `k` on a charted space is read in the preferred chart at `x` as
`k ∘ (chartAt H x).symm`, near the coordinate `chartAt H x x`. This file records how such
representatives transform: under a change of chart, under composition with a continuous map
between charted spaces, and how punctured neighbourhoods are carried by the inverse chart. These
are the facts needed to read a local notion of one variable (meromorphy, orders, ...) on a
charted space in its preferred charts and to check that it is well behaved. Some global properties
of the model space also pass to the charted space: having no isolated points, having no countable
set with nonempty interior, being Hausdorff locally, first countability, and, for a Lindelöf charted
space, second countability and smallness. A property of charts that is local in the sense that it
holds on a chart as soon as it holds near every point of its source holds on a whole family of
charts exactly when it holds on a covering subfamily; this is how a notion defined in the preferred
charts is shown to be independent of the atlas. Finally, the charts of an open subspace extend to
the whole space, so an atlas is assembled from an atlas of an open subspace and charts at the
remaining points.

## Main results

* `TauCeti.tendsto_chartAt_symm_nhdsNE`: the inverse of the chart at `x` maps punctured
  neighbourhoods of `chartAt H x x` into punctured neighbourhoods of `x`.
* `TauCeti.tendsto_chartAt_nhdsNE`: conversely, the chart at `x` maps punctured neighbourhoods of
  `x` into punctured neighbourhoods of `chartAt H x x`.
* `TauCeti.comp_symm_eventuallyEq_comp_chartAt_symm_comp`: the representative of `k` in a chart `e`
  at `x` is its representative in the preferred chart composed with the transition map.
* `TauCeti.comp_comp_chartAt_symm_eventuallyEq`: the representative of `k ∘ φ` is the
  representative of `k` composed with the representative of `φ`.
* `TauCeti.forall_mem_iff_of_iUnion_source_eq_univ`: a chart-local property holds on every chart
  of a family exactly when it holds on the charts of a subfamily whose sources cover the space.
* `TauCeti.nonempty_chartedSpace_of_isOpen`: the charts of an open subspace, together with charts
  at the points outside it, form an atlas of the whole space;
  `TauCeti.nonempty_chartedSpace_of_isOpen_of_homeomorph` allows the charts at the points outside
  it to take values in a homeomorphic model.
* `TauCeti.chartedSpaceOfOpenParametrizations`: the inverses of a covering family of open
  parametrizations form an atlas with a prescribed chart at each point.
* `ChartedSpace.perfectSpace`: a charted space over a space without isolated points has no
  isolated points.
* `ChartedSpace.firstCountableTopology`: a charted space over a first countable model space is
  first countable.
* `ChartedSpace.isEmpty_of_discreteTopology`: so a nonempty discrete space has no atlas modelled on
  such a space.
* `ChartedSpace.dense_compl_of_countable`: countable sets have dense complements in a charted
  space over a model space where they do.
* `ChartedSpace.exists_opens_mem_t2Space`: a charted space over a Hausdorff model space is locally
  Hausdorff.
* `ChartedSpace.secondCountable_of_lindelof`: a Lindelöf charted space over a second-countable
  model space is second countable.
* `ChartedSpace.small_of_lindelof`: a Lindelöf charted space over a `v`-small model space is
  `v`-small, so it has a homeomorphic copy `Shrink.{v} X` in `Type v`.
-/

public section

open Filter Topology

universe v

namespace TauCeti

variable {H H' X Y : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace X]
  [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y] {x : X}

/-- The inverse of the chart at `x` maps punctured neighbourhoods of `chartAt H x x` into
punctured neighbourhoods of `x`. -/
theorem tendsto_chartAt_symm_nhdsNE (x : X) :
    Tendsto (chartAt H x).symm (𝓝[≠] (chartAt H x x)) (𝓝[≠] x) :=
  (chartAt H x).tendsto_symm_nhdsNE (mem_chart_source H x)

/-- The chart at `x` maps punctured neighbourhoods of `x` into punctured neighbourhoods of
`chartAt H x x`. -/
theorem tendsto_chartAt_nhdsNE (x : X) :
    Tendsto (chartAt H x) (𝓝[≠] x) (𝓝[≠] (chartAt H x x)) :=
  (chartAt H x).tendsto_nhdsNE (mem_chart_source H x)

/-- Near `chartAt H x x`, the representative of `k ∘ φ` is the representative of `k` composed with
the representative of `φ`. -/
theorem comp_comp_chartAt_symm_eventuallyEq {α : Type*} (k : Y → α) {φ : X → Y}
    (hφ : ContinuousAt φ x) :
    (k ∘ φ) ∘ (chartAt H x).symm =ᶠ[𝓝 (chartAt H x x)]
      (k ∘ (chartAt H' (φ x)).symm) ∘ fun z ↦ chartAt H' (φ x) (φ ((chartAt H x).symm z)) := by
  have hcont : Tendsto (fun z ↦ φ ((chartAt H x).symm z)) (𝓝 (chartAt H x x)) (𝓝 (φ x)) :=
    hφ.tendsto.comp ((chartAt H x).tendsto_symm (mem_chart_source H x))
  filter_upwards [hcont.eventually (chart_source_mem_nhds H' (φ x))] with z hz
  simp [(chartAt H' (φ x)).left_inv hz]

section T2

variable [T2Space X]

end T2

section OpenParametrizations

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] {ι : Sort*}

variable (F : ι → OpenPartialHomeomorph H M) (iAt : M → ι)
  (hcover : ∀ x, x ∈ (F (iAt x)).target)

end OpenParametrizations

end TauCeti

/-- A Lindelöf charted space over a second-countable model space is second countable. -/
theorem ChartedSpace.secondCountable_of_lindelof (H X : Type*) [TopologicalSpace H]
    [SecondCountableTopology H] [TopologicalSpace X] [ChartedSpace H X] [LindelofSpace X] :
    SecondCountableTopology X := by
  obtain ⟨s, hsc, hsU⟩ := LindelofSpace.elim_nhds_subcover (fun x : X ↦ (chartAt H x).source)
    fun x ↦ chart_source_mem_nhds H x
  exact ChartedSpace.secondCountable_of_countable_cover H hsU hsc
