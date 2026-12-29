/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/FiniteBundleAtlas/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Finite atlases of bundle charts

Let `M` be a manifold modelled on `E` and `V → M` a fibre bundle with model fibre `F`. A
`TauCeti.FiniteBundleAtlas E M F V` is a finite cover of `M` by open sets `dom i`, each with compact
closure inside the source of the preferred manifold chart and the base set of the preferred bundle
trivialization at a point `center i`. Every compact Hausdorff manifold has one
(`TauCeti.FiniteBundleAtlas.nonempty`), even one whose chart domains have
closures inside any prescribed open neighbourhoods of their centres
(`TauCeti.FiniteBundleAtlas.exists_closure_dom_subset`), or, for a model space in which closed
balls are compact, one whose chart images are open balls
(`TauCeti.FiniteBundleAtlas.exists_image_eq_ball`), and the chart domains of a finite bundle
atlas of a Hausdorff manifold, or of any family of its charts still covering it, have a shrinking
(`TauCeti.FiniteBundleAtlas.exists_isOpen_closure_subset_dom`). Such atlases are the finite chart
data from which function spaces of sections, such as Sobolev spaces, are built chartwise.

The same chart domains serve as a finite bundle atlas of any other fibre bundle `V'` over `M` as
soon as their closures also lie in the base sets of the preferred trivializations of `V'`
(`TauCeti.FiniteBundleAtlas.ofBaseSet`); such joint atlases exist on every compact Hausdorff
manifold (`TauCeti.FiniteBundleAtlas.exists_closure_dom_subset_baseSet`).

In chart `i` a section `s` is read as the `F`-valued function `A.coord i s` on the open set
`A.image i = chart i '' dom i` of the model space. On the overlap `A.overlap i i'` of two charts,
read in chart `i'`, the coordinates in chart `i'` are the coordinate change of the bundle applied
to the coordinates in chart `i` composed with the chart transition `A.transition i i'`
(`TauCeti.FiniteBundleAtlas.coord_eq_coordChange`). For a `Cⁿ` manifold without boundary modelled
on a real normed space, chart transitions are `Cⁿ` on the overlaps
(`TauCeti.FiniteBundleAtlas.contDiffOn_transition`); for a `C¹` manifold they are differentiable
(`TauCeti.FiniteBundleAtlas.differentiableOn_transition`). Charts of manifolds modelled on the
closed upper half-plane are read in `ℂ` in
`TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.HalfPlane`.

## Main definitions

* `TauCeti.FiniteBundleAtlas E M F V`: a finite cover of `M` by relatively compact open sets inside
  preferred manifold and bundle charts.
* `TauCeti.FiniteBundleAtlas.image`, `TauCeti.FiniteBundleAtlas.overlap`: chart images of the chart
  domains and of their pairwise intersections.
* `TauCeti.FiniteBundleAtlas.transition`: the chart transition between two charts.
* `TauCeti.FiniteBundleAtlas.coord`: a section read in a chart.
* `TauCeti.FiniteBundleAtlas.preferredChartReading_center`: the reading of a section in the
  preferred charts at the centre of a chart is its reading in that chart.
* `TauCeti.FiniteBundleAtlas.chartSection`: the section with prescribed coordinates on the domain
  of one chart, extended by zero.
* `TauCeti.FiniteBundleAtlas.ofBaseSet`: the charts of an atlas of `V` as an atlas of `V'`.
* `TauCeti.FiniteBundleAtlas.enlarge`: the same charts with larger chart domains.
* `TauCeti.FiniteBundleAtlas.append`: the union of two finite bundle atlases of `V`.
* `TauCeti.FiniteBundleAtlas.focus`: the same charts, with a closed set inside the domain of one
  chart removed from the domains of the others.

## Main results

* `TauCeti.FiniteBundleAtlas.nonempty`: compact Hausdorff manifolds have finite bundle atlases.
* `TauCeti.FiniteBundleAtlas.exists_dom_eq`: on a compact manifold, finitely many of any family of
  admissible neighbourhoods of the points are the chart domains of a finite bundle atlas.
* `TauCeti.FiniteBundleAtlas.exists_closure_dom_subset`,
  `TauCeti.FiniteBundleAtlas.exists_closure_dom_subset_baseSet`: existence of atlases subordinate
  to given neighbourhoods, and of joint atlases.
* `TauCeti.FiniteBundleAtlas.compactSpace`: a manifold with a finite bundle atlas is compact.
* `TauCeti.FiniteBundleAtlas.exists_isOpen_closure_subset_dom`: the chart domains of a finite
  bundle atlas of a Hausdorff manifold, or of any family of its charts still covering it, have a
  shrinking.
* `TauCeti.FiniteBundleAtlas.eq_of_forall_eqOn_coord`: a section is determined by its chart
  expressions on the chart images.
* `TauCeti.FiniteBundleAtlas.coord_eq_coordChange`: coordinates in two charts differ by the
  coordinate change of the bundle; `TauCeti.FiniteBundleAtlas.coord_eq_coordChangeL_coord` and
  `TauCeti.FiniteBundleAtlas.coord_chart_eq_coordChangeL_coord_chart` are the same for charts of
  two different atlases.
* `TauCeti.FiniteBundleAtlas.exists_continuous_coord_eqOn`: functions continuous on the chart
  images and related by these coordinate changes are the chart expressions of a continuous section.
* `TauCeti.FiniteBundleAtlas.contDiffOn_transition`: chart transitions of a `Cⁿ` manifold are `Cⁿ`.
* `TauCeti.FiniteBundleAtlas.differentiableOn_transition`: chart transitions are differentiable
  for a `C¹` manifold.
* `TauCeti.FiniteBundleAtlas.exists_bound_comp_chart_symm`: a `C¹` function read in a chart is
  bounded, with bounded derivative, on the chart image.
* `TauCeti.FiniteBundleAtlas.exists_contDiff_eqOn_comp_chart_symm`: a `Cⁿ` function supported in
  a chart domain, read in the chart and extended by zero, is `Cⁿ` on the model space.
* `TauCeti.FiniteBundleAtlas.contMDiff_smul_chartSection`: a `Cⁿ` cutoff supported in a chart
  domain times a section that is `Cⁿ` in that chart is a `Cⁿ` section.
* `TauCeti.FiniteBundleAtlas.contDiffOn_coord`: the chart coordinates of a `Cᵏ` section of a `Cᵏ`
  vector bundle are `Cᵏ`, on an open set containing the compact image of the closure of the chart
  domain (`TauCeti.FiniteBundleAtlas.chart_image_closure_dom_subset`), in particular on the chart
  image (`TauCeti.FiniteBundleAtlas.contDiffOn_coord_image`). More generally, the
  expression of such a section in any chart of the maximal atlas and any trivialization of the
  trivialization atlas is `Cᵏ` (`TauCeti.contDiffOn_trivialization_comp_chart_symm_of_contMDiff`).
* `TauCeti.FiniteBundleAtlas.contMDiff_of_forall_contDiffOn_coord`: conversely, a section whose
  chart expressions are `Cⁿ` on the chart images is `Cⁿ`.
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped Manifold Topology

universe u

namespace TauCeti

section Atlas

variable (E : Type u) [TopologicalSpace E] (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  (F : Type*) [TopologicalSpace F] (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

/-- A finite atlas of bundle charts: finitely many open sets `dom i` covering `M`, each with compact
closure contained in the source of the preferred manifold chart `chartAt E (center i)` and in the
base set of the preferred trivialization `trivializationAt F V (center i)`. Relative compactness
makes continuous functions on these chart sources and base sets, such as the coordinate changes of
the bundle, bounded on the chart domains. -/
structure FiniteBundleAtlas where
  /-- The number of charts. -/
  n : ℕ
  /-- The point whose preferred charts are used for the `i`th chart. -/
  center : Fin n → M
  /-- The domain of the `i`th chart. -/
  dom : Fin n → Set M
  isOpen_dom : ∀ i, IsOpen (dom i)
  isCompact_closure_dom : ∀ i, IsCompact (closure (dom i))
  closure_dom_subset_source : ∀ i, closure (dom i) ⊆ (chartAt E (center i)).source
  closure_dom_subset_baseSet : ∀ i, closure (dom i) ⊆ (trivializationAt F V (center i)).baseSet
  iUnion_dom : ⋃ i, dom i = univ

variable {E M F V}
  {F' : Type*} [TopologicalSpace F'] {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, TopologicalSpace (V' x)] [FiberBundle F' V']

namespace FiniteBundleAtlas

/-- **Atlases with prescribed chart domains.** On a compact manifold, let `D x` be an open
neighbourhood of each point `x` whose closure is compact and lies in the source of the preferred
manifold chart and the base set of the preferred bundle trivialization at `x`. Then finitely many
of the sets `D x` are the chart domains of a finite bundle atlas, `A.dom i = D (A.center i)`. -/
theorem exists_dom_eq [CompactSpace M] (D : M → Set M) (hD : ∀ x, IsOpen (D x))
    (hxD : ∀ x, x ∈ D x) (hDc : ∀ x, IsCompact (closure (D x)))
    (hDs : ∀ x, closure (D x) ⊆ (chartAt E x).source)
    (hDb : ∀ x, closure (D x) ⊆ (trivializationAt F V x).baseSet) :
    ∃ A : FiniteBundleAtlas E M F V, ∀ i, A.dom i = D (A.center i) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover D hD fun x _ ↦ mem_iUnion.2 ⟨x, hxD x⟩
  let c : Fin t.card → M := fun i ↦ (t.equivFin.symm i).val
  refine ⟨⟨t.card, c, fun i ↦ D (c i), fun i ↦ hD _, fun i ↦ hDc _, fun i ↦ hDs _, fun i ↦ hDb _,
    eq_univ_of_forall fun x ↦ ?_⟩, fun i ↦ rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, by simpa [c] using hxy⟩

/-- **Atlases subordinate to given neighbourhoods.** On a compact Hausdorff manifold, for every
family of open neighbourhoods `U x ∋ x` there is a finite bundle atlas whose chart domains have
closures inside the neighbourhood of their centre. -/
theorem exists_closure_dom_subset [CompactSpace M] [T2Space M]
    (U : M → Set M) (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x) :
    ∃ A : FiniteBundleAtlas E M F V, ∀ i, closure (A.dom i) ⊆ U (A.center i) := by
  let W : M → Set M := fun x ↦ U x ∩ ((chartAt E x).source ∩ (trivializationAt F V x).baseSet)
  have hW (x : M) : IsOpen (W x) :=
    (hU x).inter ((chartAt E x).open_source.inter (trivializationAt F V x).open_baseSet)
  have hxW (x : M) : x ∈ W x :=
    ⟨hxU x, mem_chart_source E x, mem_baseSet_trivializationAt F V x⟩
  -- Shrink each `W x` to the interior of a compact neighbourhood of `x` inside it.
  choose K hK hxK hKW using fun x ↦ exists_compact_subset (hW x) (hxW x)
  have hcl (x : M) : closure (interior (K x)) ⊆ W x :=
    (closure_mono interior_subset).trans ((hK x).isClosed.closure_subset.trans (hKW x))
  obtain ⟨A, hA⟩ := exists_dom_eq (F := F) (V := V) (fun x ↦ interior (K x))
    (fun _ ↦ isOpen_interior) hxK (fun x ↦ (hK x).closure_of_subset interior_subset)
    (fun x ↦ (hcl x).trans (inter_subset_right.trans inter_subset_left))
    fun x ↦ (hcl x).trans (inter_subset_right.trans inter_subset_right)
  exact ⟨A, fun i ↦ by rw [hA i]; exact (hcl _).trans inter_subset_left⟩

variable (A : FiniteBundleAtlas E M F V)

/-- The manifold chart of the `i`th bundle chart. -/
abbrev chart (i : Fin A.n) : OpenPartialHomeomorph M E :=
  chartAt E (A.center i)

/-- The bundle trivialization of the `i`th bundle chart. -/
abbrev triv (i : Fin A.n) : Trivialization F (π F V) :=
  trivializationAt F V (A.center i)

section OfBaseSet

variable {A} {h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F' V' (A.center i)).baseSet}

end OfBaseSet

section Enlarge

variable {A} {U : Fin A.n → Set M} {hU : ∀ j, IsOpen (U j)} {hAU : ∀ j, A.dom j ⊆ U j}
  {hUc : ∀ j, IsCompact (closure (U j))}
  {hUs : ∀ j, closure (U j) ⊆ (A.chart j).source ∩ (A.triv j).baseSet}

end Enlarge

section Append

variable (B : FiniteBundleAtlas E M F V)

end Append

section Focus

variable {i : Fin A.n} {L : Set M} (hL : IsClosed L) (hLi : L ⊆ A.dom i)

end Focus

end FiniteBundleAtlas

end Atlas

section Coordinates

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {F : Type*} [TopologicalSpace F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

namespace FiniteBundleAtlas

variable (A : FiniteBundleAtlas E M F V)

end FiniteBundleAtlas

end Coordinates

section ScalarLinear

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type u} [TopologicalSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

namespace FiniteBundleAtlas

variable (A : FiniteBundleAtlas E M F V)

end FiniteBundleAtlas

end ScalarLinear

section Linear

variable {E : Type u} [TopologicalSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

namespace FiniteBundleAtlas

variable (A : FiniteBundleAtlas E M F V)

variable {A}

end FiniteBundleAtlas

end Linear

section Smooth

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {k : WithTop ℕ∞} [IsManifold 𝓘(ℝ, E) k M] [ContMDiffVectorBundle k F V 𝓘(ℝ, E)]

namespace FiniteBundleAtlas

variable (A : FiniteBundleAtlas E M F V)

end FiniteBundleAtlas

end Smooth

section SmoothChartSection

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {n : WithTop ℕ∞} [IsManifold 𝓘(ℝ, E) n M] [ContMDiffVectorBundle n F V 𝓘(ℝ, E)]

namespace FiniteBundleAtlas

variable {A : FiniteBundleAtlas E M F V}

end FiniteBundleAtlas

end SmoothChartSection

end TauCeti
