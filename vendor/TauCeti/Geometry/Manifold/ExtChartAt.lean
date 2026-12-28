/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/ExtChartAt.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Sets.Compacts
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Topology.ContinuousOn.PuncturedNhds

/-!
# Coordinate overlaps, measurability and precompact chart neighborhoods

Mathlib's extended chart at a point is a `PartialEquiv` between a manifold and its model vector
space. Its restrictions to the chart source and target are mutually continuous, so it is a
partial homeomorphism onto its (not necessarily open) target
(`TauCeti.extChartAtPartialHomeomorph`), hence the chart restricted to its source is a measurable
embedding for Borel measurable spaces. This is the form used to transport measures between a
manifold and coordinates. Conversely, a subset of a chart source is measurable exactly when its
coordinate image is.

Before choosing a measurable structure on the manifold, chart measurability expresses
measurability in each preferred chart. When the chart space `H` is locally compact, compact sets
have finite open chart covers whose coordinate images lie in compact subsets of the chart targets,
even without Hausdorffness. On a sigma-compact Hausdorff manifold these compact coordinate sets
can instead be chosen to give a locally finite cover of the whole manifold.

The extended chart of a product manifold has the product of the targets of the factor charts as
its target (`TauCeti.extChartAt_prod_target`), and it and its inverse act componentwise
(`TauCeti.extChartAt_prod_apply`, `TauCeti.extChartAt_prod_symm_apply`). The intrinsic chart
source `TauCeti.chartSource` at a point is an open subset of the manifold; a product of such
sources lies in the source of the extended product chart. On a product `M × E'` with a normed
space `E'`, the extended chart is the chart of `M` on the first factor and the identity on `E'`
(`TauCeti.extChartAt_prod_modelSpace_apply`, `TauCeti.extChartAt_prod_modelSpace_symm_apply`),
with target the chart target of `M` times `E'` (`TauCeti.extChartAt_prod_modelSpace_target`).
Consequently, the slices of a coordinate expression of a function on `M × E'` are the slices of the
function itself, read in the chart of `M` (`TauCeti.comp_extChartAt_symm_prodMk_left`,
`TauCeti.comp_extChartAt_symm_prodMk_right`), and local independence of the `E'` component
(second factor) passes to coordinate expressions (`TauCeti.eventually_comp_extChartAt_symm_eq`).

Coordinate changes transport images of subsets of chart overlaps and are injective there,
without differentiability assumptions, and they take values in the range of the model; for a
boundaryless model, their domains are open. A compact coordinate set of a chart is covered by
finitely many compact pieces, each in the overlap with one of a given family of charts at points of
the manifold. On an open subset, extended chart targets lie in the ambient chart targets, and
inverse charts agree through inclusion on the smaller target. The ambient chart at a point of an
open subset, restricted to that subset, has the same extended target and, up to inclusion, the same
inverse as the inherited chart. On an open subset of a normed space all charts coincide and the
inverse charts fix the points of the subset. Near a chart point the inverse charts of nested open
subsets likewise differ only by the inclusion. When the model vector space is also a real normed
space, every chart point has a neighbourhood within the model range, inside the chart target, that
is convex over `ℝ` and has unique derivatives over the field of the model, so that flat calculus
applies even when the manifold has boundary.

## Main results

* `IsLocalMin.comp_extChartAt_symm`, `IsLocalMax.comp_extChartAt_symm` and
  `IsLocalExtr.comp_extChartAt_symm`: local extrema pass to the preferred coordinate expression.

* `TauCeti.extChartAt_prod_modelSpace_apply` and `TauCeti.extChartAt_prod_modelSpace_symm_apply`:
  the extended chart of `M × E'` for a normed space `E'` is the identity on `E'`.
* `TauCeti.comp_extChartAt_symm_prodMk_left`, `TauCeti.comp_extChartAt_symm_prodMk_right` and
  `TauCeti.eventually_comp_extChartAt_symm_eq`: slices of coordinate expressions on `M × E'`.
* `TauCeti.extChartAt_model_symm_eq_chartAt_symm`,
  `TauCeti.extChartAt_model_apply_eq_chartAt_apply`: on a manifold modelled on its model space, the
  preferred extended chart is the preferred chart.
* `TauCeti.comp_extChartAt_symm_comp_extChartAt_eventuallyEq`: a chart representative
  composed with its chart agrees locally with the original function.
* `ModelWithCorners.tendsto_extChartAt_nhdsNE`, `ModelWithCorners.tendsto_extChartAt_symm_nhdsNE`:
  punctured neighbourhoods at a point and at its extended chart image map into one another (the
  inverse direction for a boundaryless model). `ModelWithCorners.tendsto_prodMk_extChartAt_nhdsNE`
  is the same with an extra factor carried along.
* `TauCeti.measurableEmbedding_extChartAt_restrict`: an extended chart restricted to its source is
  a measurable embedding.
* `MeasurableSet.image_extChartAt`: for a Borel measurable space on the manifold, the image of a
  measurable subset of a chart source is measurable in the model space, for any measurable space
  on the model space in which open sets are measurable.
* `TauCeti.measurableSet_image_extChartAt_iff`: for Borel measurable spaces on the manifold and
  the model space, a subset of a chart source is measurable exactly when its image in the model
  space is.
* `ContinuousOn.extend_comp_extend_symm`: the coordinate expression of a map continuous on a set
  is continuous on its domain, for extended charts over any models.
* `TauCeti.isLocallyClosed_extChartAt_target`, `TauCeti.locallyCompactSpace_extChartAt_target`:
  every extended chart target is locally closed, hence locally compact over a locally compact
  model.
* `CompleteSpace.of_locallyCompact_manifold`: a nonempty locally compact manifold is modelled on a
  complete space.
* `TauCeti.exists_countable_chartExhaustion`: a sigma-compact manifold with locally compact model
  is covered by the sources of countably many charts, whose targets have compact exhaustions.
* `TauCeti.IsChartMeasurable`: chartwise measurability without a measurable structure on the
  manifold.
* `TauCeti.IsChartMeasurable.measurableSet_inter_preimage`: measurable parameter pieces for maps
  continuous only on their measurable domain.
* `TauCeti.exists_open_extChartAt_overlap`: an open neighborhood in the model space carrying an
  overlap between two inherited extended charts under `ModelWithCorners.extendCoordChange`.
* `TauCeti.isOpen_setOf_extChartAt_symm_mem`: openness in an inherited chart target of the points
  represented in a relatively open subset of another inherited chart target.
* `TauCeti.exists_finite_precompact_chart_cover` and
  `TauCeti.exists_finite_precompact_chart_cover_of_isOpen_cover`: finite open chart covers (and
  refinements of open covers) with compact coordinate bounds for compact subsets of manifolds
  modelled on a locally compact space.
* `TauCeti.exists_finite_compact_chart_cover` and
  `TauCeti.exists_finite_compact_chart_cover_of_opens_cover`: a compact manifold modelled on a
  locally compact space is covered by the relative interiors of finitely many compact coordinate
  sets, subordinate to any given open cover.
* `TauCeti.CompactChartAtlas`: a finite family of compact coordinate sets whose relative interiors
  cover `M`; `TauCeti.CompactChartAtlas.instNonempty` provides one on a compact manifold modelled
  on a locally compact space, and conversely a nonempty manifold with one is modelled on a locally
  compact vector space (`TauCeti.CompactChartAtlas.locallyCompactSpace`).
* `TauCeti.exists_locallyFinite_compact_extChartAt_cover`: a locally finite compact coordinate
  cover of a locally compact, sigma-compact Hausdorff manifold.
* `Topology.IsInducing.exists_isOpen_extChartAt_prodMk_mem`: along an inducing map out of a
  manifold, an open set cutting the source of the chart at `x₀` down to points whose chart image,
  paired with a fixed point `v`, stays in a given neighbourhood of `(chart point, v)`.
* `TauCeti.exists_ball_inter_range_subset_extChartAt`: a small ball about the chart point,
  intersected with the model range, lies in the chart target and over a given neighbourhood;
  `TauCeti.convex_uniqueDiffOn_ball_inter_range_extChartAt`: such a set is convex, has unique
  derivatives and contains the chart point.
* `TauCeti.exists_convex_uniqueDiffOn_mem_nhdsWithin_extChartAt`: a convex neighbourhood of the
  chart point within the model range, inside the chart target, with unique derivatives and
  interior accumulating at the chart point;
  `TauCeti.exists_convex_subset_mem_nhdsWithin_extChartAt_target` gives a convex neighbourhood
  within the target of any point of a chart target.
* `TauCeti.exists_contDiffBump_extChartAt_subset`: a bump function in the chart at an interior
  point `x` of a manifold, with closed outer ball in the chart target and image in a given
  neighbourhood of `x`; `TauCeti.isCompact_extChartAt_symm_image_closedBall` shows that the image
  of any closed ball in a chart target is compact, and
  `TauCeti.extChartAt_symm_image_closedBall_mem_nhds` that the image of a closed ball of positive
  radius about the chart point is a neighbourhood of `x`.
* `OpenPartialHomeomorph.extend_modelWithCornersSelf`,
  `OpenPartialHomeomorph.isOpen_extend_target_inter_preimage` and
  `OpenPartialHomeomorph.mem_interior_extend_target_inter_preimage`: topological properties of
  extended charts.
-/

public section

open scoped Manifold Topology

universe u

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- A local minimum remains a local minimum in the preferred extended chart. -/
theorem _root_.IsLocalMin.comp_extChartAt_symm {α : Type*} [Preorder α] {f : M → α} {x : M}
    (h : IsLocalMin f x) :
    IsLocalMin (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  have hm : IsLocalMin f ((extChartAt I x).symm (extChartAt I x x)) := by
    rwa [extChartAt_to_inv]
  exact hm.comp_continuous (continuousAt_extChartAt_symm x)

/-- A local maximum remains a local maximum in the preferred extended chart. -/
theorem _root_.IsLocalMax.comp_extChartAt_symm {α : Type*} [Preorder α] {f : M → α} {x : M}
    (h : IsLocalMax f x) :
    IsLocalMax (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  IsLocalMin.comp_extChartAt_symm (α := αᵒᵈ) h

/-- A local extremum remains a local extremum in the preferred extended chart. -/
theorem _root_.IsLocalExtr.comp_extChartAt_symm {α : Type*} [Preorder α] {f : M → α} {x : M}
    (h : IsLocalExtr f x) :
    IsLocalExtr (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  h.elim (fun hm ↦ Or.inl (hm.comp_extChartAt_symm (I := I)))
    (fun hm ↦ Or.inr (hm.comp_extChartAt_symm (I := I)))

section ProdChart

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

end ProdChart

/-- Near the center of an extended chart, composing a chart representative with the chart
recovers the original function. No continuity of the function is needed. -/
theorem comp_extChartAt_symm_comp_extChartAt_eventuallyEq {α : Type*} (f : M → α) (x : M) :
    (f ∘ (extChartAt I x).symm) ∘ extChartAt I x =ᶠ[𝓝 x] f := by
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  exact congrArg f ((extChartAt I x).left_inv hy)

/-- Changing extended coordinates transports the coordinate image of a subset of the overlap
onto its image in the second chart. No differentiability assumption is needed. -/
theorem extChartAt_coordChange_image (α β : M) {s : Set M}
    (hsub : s ⊆ (extChartAt I α).source ∩ (extChartAt I β).source) :
    ((extChartAt I α).symm ≫ extChartAt I β) '' ((extChartAt I α) '' s) =
      (extChartAt I β) '' s := by
  simp only [Set.image_image]
  apply Set.image_congr
  intro x hx
  exact congrArg (extChartAt I β) ((extChartAt I α).left_inv (hsub hx).1)

/-- Extended coordinate changes are injective on the coordinate image of any subset of the
chart overlap. No differentiability assumption is needed. -/
theorem injOn_extChartAt_coordChange (α β : M) {s : Set M}
    (hsub : s ⊆ (extChartAt I α).source ∩ (extChartAt I β).source) :
    Set.InjOn ((extChartAt I α).symm ≫ extChartAt I β) ((extChartAt I α) '' s) := by
  apply ((extChartAt I α).symm ≫ extChartAt I β).injOn.mono
  rintro _ ⟨x, hx, rfl⟩
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source, Set.mem_inter_iff,
    Set.mem_preimage, (extChartAt I α).left_inv (hsub hx).1]
  exact ⟨(extChartAt I α).map_source (hsub hx).1, (hsub hx).2⟩

end TauCeti

namespace TopologicalSpace.Opens

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

end TopologicalSpace.Opens

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

namespace Manifold

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']

end Manifold

/-- An extended chart target is measurable in the model space. -/
theorem measurableSet_extChartAt_target [MeasurableSpace E] [OpensMeasurableSpace E]
    (x : M) : MeasurableSet (extChartAt I x).target := by
  rw [extChartAt_target]
  exact ((chartAt H x).open_target.preimage I.continuous_symm).measurableSet.inter
    I.isClosed_range.measurableSet

/-- An extended chart target is locally closed in the model space: it is the intersection of an
open subset with the closed range of the model. -/
theorem isLocallyClosed_extChartAt_target (x : M) : IsLocallyClosed (extChartAt I x).target :=
  extChartAt_target (I := I) x ▸
    ((chartAt H x).open_target.preimage I.continuous_symm).isLocallyClosed.inter
      I.isClosed_range.isLocallyClosed

/-- On a manifold with locally compact model, each extended chart target is locally compact, being
locally closed. -/
instance locallyCompactSpace_extChartAt_target [LocallyCompactSpace E] (x : M) :
    LocallyCompactSpace (extChartAt I x).target :=
  (isLocallyClosed_extChartAt_target x).locallyCompactSpace

/-- The coordinate image of an open subset of a chart source is measurable, without a
measurable structure on the manifold. -/
theorem _root_.IsOpen.measurableSet_image_extChartAt_source_inter
    [MeasurableSpace E] [OpensMeasurableSpace E] {u : Set M} (hu : IsOpen u) (x : M) :
    MeasurableSet ((extChartAt I x) '' ((extChartAt I x).source ∩ u)) := by
  obtain ⟨v, hv, heq⟩ := continuousOn_iff'.mp (continuousOn_extChartAt_symm (I := I) x) u hu
  rw [(extChartAt I x).image_source_inter_eq', Set.inter_comm, heq]
  exact hv.measurableSet.inter (measurableSet_extChartAt_target (I := I) x)

/-- A set is chart measurable when its part in each preferred chart has measurable coordinate
image. This condition does not install a measurable-space structure on the manifold. -/
def IsChartMeasurable (I : ModelWithCorners 𝕜 E H) [MeasurableSpace E] (s : Set M) : Prop :=
  ∀ x : M, MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' s)

/-- The empty set is chart measurable for any measurable structure on the model space;
no `OpensMeasurableSpace` assumption is needed. -/
@[simp]
theorem isChartMeasurable_empty [MeasurableSpace E] :
    IsChartMeasurable I (∅ : Set M) := by
  intro x
  simp only [Set.preimage_empty, Set.inter_empty, MeasurableSet.empty]

/-- Chart measurability is equivalent to measurability of the source-restricted chart images. -/
theorem isChartMeasurable_iff [MeasurableSpace E] (s : Set M) :
    IsChartMeasurable I s ↔
      ∀ x : M, MeasurableSet ((extChartAt I x) '' ((extChartAt I x).source ∩ s)) := by
  simp only [IsChartMeasurable, PartialEquiv.image_source_inter_eq']

/-- Open sets are chart measurable. -/
theorem _root_.IsOpen.isChartMeasurable [MeasurableSpace E] [OpensMeasurableSpace E]
    {s : Set M} (hs : IsOpen s) : IsChartMeasurable I s := by
  rw [isChartMeasurable_iff]
  exact fun x ↦ hs.measurableSet_image_extChartAt_source_inter x

/-- Chart measurability is closed under intersections. -/
theorem IsChartMeasurable.inter [MeasurableSpace E] {s t : Set M}
    (hs : IsChartMeasurable I s) (ht : IsChartMeasurable I t) :
    IsChartMeasurable I (s ∩ t) := by
  intro x
  rw [Set.preimage_inter, Set.inter_inter_distrib_left]
  exact (hs x).inter (ht x)

/-- Chart measurability is closed under unions. -/
theorem IsChartMeasurable.union [MeasurableSpace E] {s t : Set M}
    (hs : IsChartMeasurable I s) (ht : IsChartMeasurable I t) :
    IsChartMeasurable I (s ∪ t) := by
  intro x
  rw [Set.preimage_union, Set.inter_union_distrib_left]
  exact (hs x).union (ht x)

/-- Chart measurability is closed under differences. -/
theorem IsChartMeasurable.diff [MeasurableSpace E] {s t : Set M}
    (hs : IsChartMeasurable I s) (ht : IsChartMeasurable I t) :
    IsChartMeasurable I (s \ t) := by
  intro x
  simpa only [Set.preimage_sdiff, Set.inter_sdiff_distrib_left] using (hs x).diff (ht x)

/-- A chart-measurable set contained in a chart source has measurable coordinate image. -/
theorem IsChartMeasurable.image_extChartAt [MeasurableSpace E] {s : Set M}
    (hs : IsChartMeasurable I s) (x : M) (hsub : s ⊆ (extChartAt I x).source) :
    MeasurableSet ((extChartAt I x) '' s) := by
  rw [(extChartAt I x).image_eq_target_inter_inv_preimage hsub]
  exact hs x

/-- Around any point `x` of an open set `V`, there is an open neighborhood `u ⊆ V` in the extended
chart source at `x` whose coordinate image lies in a compact subset `b` of `(extChartAt I x).target`
with `b ⊆ (extChartAt I x).symm ⁻¹' V`. The manifold need not be Hausdorff. -/
theorem exists_precompact_extChartAt_neighborhood_of_isOpen [LocallyCompactSpace H]
    {V : Set M} (hV : IsOpen V) {x : M} (hxV : x ∈ V) :
    ∃ u : Set M, ∃ b : Set E, IsOpen u ∧ x ∈ u ∧ u ⊆ V ∧ u ⊆ (extChartAt I x).source ∧
      IsCompact b ∧ b ⊆ (extChartAt I x).target ∧ b ⊆ (extChartAt I x).symm ⁻¹' V ∧
      (extChartAt I x) '' u ⊆ b := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨k, hk, hx, hs⟩ := exists_compact_subset
    ((isOpen_extChartAt_source (I := I) x).inter hV) ⟨mem_extChartAt_source x, hxV⟩
  have hsource : k ⊆ (extChartAt I x).source := fun _ hy ↦ (hs hy).1
  have hkV : k ⊆ V := fun _ hy ↦ (hs hy).2
  refine ⟨interior k, (extChartAt I x) '' k, isOpen_interior, hx, interior_subset.trans hkV,
    interior_subset.trans hsource,
    hk.image_of_continuousOn ((continuousOn_extChartAt x).mono hsource), ?_, ?_,
    Set.image_mono interior_subset⟩
  · exact (Set.image_mono hsource).trans (extChartAt I x).image_source_eq_target.subset
  · rintro _ ⟨y, hyk, rfl⟩
    rw [Set.mem_preimage, (extChartAt I x).left_inv (hsource hyk)]
    exact hkV hyk

/-- Any open cover `V` of a compact set `s` admits a finite refinement by open chart neighborhoods
`u i ⊆ V (r i)` with compact coordinate bounds `b i` inside the corresponding chart targets and
inverse-chart preimages of `V (r i)`, without a Hausdorff assumption on the manifold. -/
theorem exists_finite_precompact_chart_cover_of_isOpen_cover [LocallyCompactSpace H]
    {s : Set M} (hs : IsCompact s) {κ : Type*} {V : κ → Set M}
    (hV : ∀ j, IsOpen (V j)) (hsV : s ⊆ ⋃ j, V j) :
    ∃ (n : ℕ) (r : Fin n → κ) (α : Fin n → M) (u : Fin n → Set M) (b : Fin n → Set E),
      (∀ i, α i ∈ V (r i) ∧ IsOpen (u i) ∧ u i ⊆ V (r i) ∧ u i ⊆ (extChartAt I (α i)).source ∧
        IsCompact (b i) ∧ b i ⊆ (extChartAt I (α i)).target ∧
        b i ⊆ (extChartAt I (α i)).symm ⁻¹' V (r i) ∧ (extChartAt I (α i)) '' u i ⊆ b i) ∧
      s ⊆ ⋃ i, u i := by
  classical
  choose j hj using fun x : s ↦ Set.mem_iUnion.mp (hsV x.property)
  choose u b hu hx huV hsource hb htarget hbV himage using fun x : s ↦
    exists_precompact_extChartAt_neighborhood_of_isOpen (I := I) (hV (j x)) (hj x)
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover u hu
    (fun x hxs ↦ Set.mem_iUnion.mpr ⟨⟨x, hxs⟩, hx ⟨x, hxs⟩⟩)
  let q : Fin t.card → s := fun i ↦ (t.equivFin.symm i).val
  refine ⟨t.card, fun i ↦ j (q i), fun i ↦ (q i : M), fun i ↦ u (q i), fun i ↦ b (q i), ?_, ?_⟩
  · exact fun i ↦ ⟨hj (q i), hu _, huV _, hsource _, hb _, htarget _, hbV _, himage _⟩
  · intro x hxs
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht hxs)
    exact Set.mem_iUnion.mpr ⟨t.equivFin ⟨y, hy⟩, by simpa [q] using hxy⟩

/-- A compact set has a finite open chart cover with compact coordinate bounds inside the
corresponding chart targets, without a Hausdorff assumption on the manifold. -/
theorem exists_finite_precompact_chart_cover [LocallyCompactSpace H] {s : Set M}
    (hs : IsCompact s) :
    ∃ n : ℕ, ∃ α : Fin n → M, ∃ u : Fin n → Set M, ∃ b : Fin n → Set E,
      (∀ i, IsOpen (u i) ∧ u i ⊆ (extChartAt I (α i)).source ∧ IsCompact (b i) ∧
        b i ⊆ (extChartAt I (α i)).target ∧ (extChartAt I (α i)) '' u i ⊆ b i) ∧
      s ⊆ ⋃ i, u i := by
  obtain ⟨n, -, α, u, b, h, hs'⟩ := exists_finite_precompact_chart_cover_of_isOpen_cover (I := I)
    hs (V := fun _ : Unit ↦ Set.univ) (fun _ ↦ isOpen_univ)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨(), Set.mem_univ x⟩)
  exact ⟨n, α, u, b, fun i ↦ ⟨(h i).2.1, (h i).2.2.2.1, (h i).2.2.2.2.1, (h i).2.2.2.2.2.1,
    (h i).2.2.2.2.2.2.2⟩, hs'⟩

variable [MeasurableSpace M] [BorelSpace M]

section BorelModel

end BorelModel

section BallInterRange

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]

end BallInterRange

section ClosedBall

open Metric Set

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {x : M}

end ClosedBall

section SelfModel

variable {𝕜 E N : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace N] [ChartedSpace E N] {z : N}

/-- On a manifold modelled on its model space, the inverse of the preferred extended chart is the
inverse of the preferred chart. -/
theorem extChartAt_model_symm_eq_chartAt_symm :
    ((extChartAt 𝓘(𝕜, E) z).symm : E → N) = (chartAt E z).symm := by
  ext; simp

/-- On a manifold modelled on its model space, the preferred extended chart sends every point to
the same coordinate as the preferred chart. -/
theorem extChartAt_model_apply_eq_chartAt_apply (x : N) :
    extChartAt 𝓘(𝕜, E) z x = chartAt E z x := by
  simp

end SelfModel

end TauCeti

namespace TopologicalSpace.Opens

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

end TopologicalSpace.Opens

namespace OpenPartialHomeomorph

section Extend

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]

/-- Extending `φ : OpenPartialHomeomorph M E` by `𝓘(𝕜, E)` gives `φ.toPartialEquiv`. -/
theorem extend_modelWithCornersSelf (φ : OpenPartialHomeomorph M E) :
    φ.extend 𝓘(𝕜, E) = φ.toPartialEquiv := by
  rw [OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl]

end Extend

end OpenPartialHomeomorph
