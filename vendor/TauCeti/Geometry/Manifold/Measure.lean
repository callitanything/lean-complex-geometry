/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Measure.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.Geometry.Manifold.Boundary.Basic
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.LocallyNull

/-!
# Null sets on manifolds

This file defines chartwise nullity for subsets of a charted manifold, without installing a
measurable structure on the manifold itself.  The definition is independent of the choice of Haar
measure on the model and has the usual subset and countable-union closure properties. On a
manifold with a finite-dimensional model a null set has empty interior, so its complement is
dense; this is how Sard's theorem produces regular values. If the model is moreover nontrivial,
every countable set is null. With a finite-dimensional model, nullity is local
(`TauCeti.isNullSet_iff_forall_exists_nhds`): it can be checked on a neighbourhood of each point,
with no countability assumption on the manifold.

Nullity of an image `f '' s` under a map between manifolds can be checked on coordinate
expressions (`TauCeti.isNullSet_image_of_forall_addHaar_image_extChartAt`): when the source is
Lindelöf, it suffices that every coordinate expression
`extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm` sends the chart image of the points of `s` seen by
both charts to a Haar-null set. This is how Sard-type statements about maps between normed spaces
pass to manifolds. Likewise, for an open set `U ⊆ M` and an open partial homeomorphism `φ`, the
extended-chart domain `(φ.extend I).target ∩ (φ.extend I).symm ⁻¹' U` differs from its interior only
along the Haar-null boundary of `range I`
(`OpenPartialHomeomorph.measure_diff_interior_extend_eq_zero`,
`OpenPartialHomeomorph.measure_restrict_interior_extend_eq`). Consequently a subset of an open set
on which a map `u` to another manifold is continuous is null once, for every pair of preferred
charts, almost every point of the interior of the chart overlap lies outside its chart image
(`TauCeti.isNullSet_of_forall_ae_extChartAt_symm_notMem`).
-/

public section

open Set
open MeasureTheory
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- A set is null on a manifold when its image in every extended chart is null for every Haar
measure on the model.  This definition needs no measurable structure on the manifold itself. -/
def IsNullSet (I : ModelWithCorners ℝ E H) [MeasurableSpace E] [hE : BorelSpace E]
    (s : Set M) : Prop :=
  let _ : BorelSpace E := hE
  ∀ x : M, ∀ (μ : Measure E) [μ.IsAddHaarMeasure],
    μ (extChartAt I x '' (s ∩ (extChartAt I x).source)) = 0

/-- The chartwise characterization of `IsNullSet`. -/
theorem isNullSet_iff (I : ModelWithCorners ℝ E H) [MeasurableSpace E] [hE : BorelSpace E]
    (s : Set M) :
    IsNullSet I s ↔ ∀ x : M, ∀ (μ : Measure E) [μ.IsAddHaarMeasure],
      μ (extChartAt I x '' (s ∩ (extChartAt I x).source)) = 0 := by
  rfl

/-- The chartwise nullity statement for a null set at a point and Haar measure. -/
theorem IsNullSet.chartwise {I : ModelWithCorners ℝ E H} [MeasurableSpace E] [BorelSpace E]
    {s : Set M} (hs : IsNullSet I s) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (extChartAt I x '' (s ∩ (extChartAt I x).source)) = 0 :=
  (isNullSet_iff I s).1 hs x μ

/-- A subset of a null set is null. -/
theorem IsNullSet.mono {I : ModelWithCorners ℝ E H} [MeasurableSpace E] [hE : BorelSpace E]
    {s t : Set M} (ht : IsNullSet I t) (hst : s ⊆ t) : IsNullSet I s := by
  rw [isNullSet_iff] at ht ⊢
  intro x μ hμ
  apply measure_mono_null _ (ht x μ)
  exact image_mono (inter_subset_inter_left _ hst)

/-- The intrinsic boundary of any finite-dimensional real manifold is chartwise null.
No measurable structure on the manifold itself is required. -/
theorem isNullSet_boundary {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M] : IsNullSet I (I.boundary M) := by
  rw [isNullSet_iff]
  intro x μ hμ
  refine measure_mono_null ?_ (I.convex_range.addHaar_frontier μ)
  rintro y ⟨z, hz, rfl⟩
  have hsource : z ∈ (chartAt H x).source := by
    simpa only [extChartAt_source] using hz.2
  exact (ModelWithCorners.isBoundaryPoint_iff_mem_frontier_range one_ne_zero
    (IsManifold.chart_mem_maximalAtlas x) hsource).mp hz.1

section ChartNull

variable {H' N : Type*} [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {u : M → N} {s A : Set M}

end ChartNull

section Image

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {f : M → N} {s : Set M}

end Image

end TauCeti
