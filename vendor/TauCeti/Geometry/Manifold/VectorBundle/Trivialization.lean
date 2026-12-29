/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Trivialization.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Topology.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas

/-!
# The fibre coordinate and partial diffeomorphism of a bundle trivialization

Near a point `v₀` of the total space of a fibre bundle, every point can be read in the preferred
trivialization at the base point `v₀.proj`. For a `C^n` model of the total space, the fibre
coordinate of such a point in that trivialization is `C^n` at `v₀`, and in the preferred chart at
`v₀` its derivative is the second projection. That points near `v₀` lie over the base set of the
trivialization is the topological fact
`Bundle.TotalSpace.eventually_proj_mem_baseSet_trivializationAt`.

For a vector bundle, the same reading applies to a `C^n` map from a normed space into the total
space: its fibre part, read through the linear map of the trivialization at the image of the base
point, is a `C^n` map between normed spaces there. Read in the same way, the inclusion of a fibre
into the total space is a continuous linear isomorphism onto the model fibre; hence it is `C^n`
and has injective derivative, whose image is the kernel of the derivative of the projection.
Moreover, every atlas trivialization of a `C^n` vector bundle is a `C^n` partial diffeomorphism
between its source in `TotalSpace F E` and its target `e.baseSet ×ˢ univ` in `B × F`, and hence a
`C^n` local diffeomorphism in both directions. A trivialization over the whole base which is
`C^n` with `C^n` partial inverse is a `C^n` diffeomorphism of the total space onto `B × F`.
Read back through such a trivialization, a `C^n` family of vectors of the model fibre is a `C^n`
section. The matrix of a fibre map in two trivializations is that map conjugated by the frames of
the trivializations.

## Main results

* `Bundle.Trivialization.contMDiffOn_scalarCoordChange`: scalar transitions between two
  maximal-atlas linear frames are `C^n` on their common base.

* `Bundle.TotalSpace.contMDiffAt_trivializationAt_snd`: the fibre coordinate in the
  trivialization at `v₀.proj` is `C^n` at `v₀`.
* `Bundle.TotalSpace.mfderiv_trivializationAt_snd`: in the preferred chart at `v₀`, the derivative
  of that fibre coordinate is the second projection.
* `ContMDiffAt.contDiffAt_continuousLinearMapAt_trivializationAt`: a `C^n` map from a normed space
  into the total space of a vector bundle has `C^n` fibre coordinates in the trivialization at the
  base point of its value.
* `TauCeti.Manifold.contMDiff_totalSpaceMk`, `TauCeti.Manifold.injective_mfderiv_totalSpaceMk`:
  the inclusion of a fibre into the total space of a vector bundle is `C^n` and has injective
  derivative.
* `TauCeti.Manifold.ker_mfderiv_proj_eq_range_mfderiv_totalSpaceMk`: the vertical tangent
  vectors, those killed by the derivative of the projection, are the derivatives of the inclusion
  of the fibre.
* `Bundle.Trivialization.toPartialDiffeomorph`, `Bundle.Trivialization.isLocalDiffeomorphAt`,
  `Bundle.Trivialization.isLocalDiffeomorphAt_symm`: an atlas trivialization of a `C^n` vector
  bundle as a `C^n` partial diffeomorphism and local diffeomorphism.
* `Bundle.Trivialization.toDiffeomorphOfBaseSetEqUniv`: a `C^n` trivialization over the whole
  base, with `C^n` partial inverse, as a `C^n` diffeomorphism `TotalSpace F E ≃ B × F`.
* `Bundle.Trivialization.contMDiffOn_section_symm`: a `C^n` family of vectors of the model fibre,
  read through an atlas trivialization, is a `C^n` section over its base set;
  `TauCeti.Manifold.contMDiffOn_symm_baseSet` and
  `TauCeti.Manifold.mdifferentiableAt_symm_of_mem_baseSet` are the special cases for a constant
  model vector, and `Bundle.Trivialization.contMDiff_section_symmL` extends a family supported in
  the base set by zero to a global `C^n` section.
* `Bundle.Trivialization.contDiffOn_coordChangeL_comp_symm`: the bundle transition operator
  composed with an inverse extended chart is `C^n` on subsets of the chart target whose
  inverse-chart images lie in both trivialization base sets.
* `Bundle.Trivialization.isOpen_interior_extChartAt_target_inter_symm_preimage_baseSet`: the
  interior of an extended chart target intersected with the inverse-chart preimage of a
  trivialization's base set is open.
* `TauCeti.contDiffOn_trivialization_comp_chart_symm_of_contMDiff`: the expression of a `C^n`
  section in a chart of the maximal atlas and an atlas trivialization is `C^n`.
* `TauCeti.Manifold.contDiffOn_trivializationAt_extChartAt_symm_prod`: the coordinates, in the
  trivialization at `α` and along the chart at `α`, of a section depending jointly on a parameter
  in a normed space are `C^n` in the parameter and the chart coordinate.
* `TauCeti.continuousAt_comp_symmL_of_contMDiffOn`: covectors `ℓ y` on the fibres along a
  continuous map that are `C^n` in the frames are continuous in the frames.
* `TauCeti.exists_mem_maximalAtlas_source_subset_baseSet`: a chart of the maximal atlas at a
  point over which two fibre bundles are trivial.
* `Bundle.Trivialization.arrowCongr_eq_comp_continuousLinearEquivAt_trans`: the matrix of a fibre
  map in two trivializations, read through identifications of the model fibres, is the map
  conjugated by the frames `L ∘ tₓ` and `L' ∘ t'ₓ`.
-/

public noncomputable section

open Bundle
open scoped Manifold

namespace Bundle.TotalSpace

variable {n : WithTop ℕ∞} {𝕜 B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] [FiberBundle F E]

end Bundle.TotalSpace

namespace ContMDiffAt

variable {n : WithTop ℕ∞} {𝕜 B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {b : G → B} {s : ∀ z, E (b z)} {z₀ : G}

end ContMDiffAt

namespace TauCeti.Manifold

variable {n : WithTop ℕ∞} {𝕜 B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] [FiberBundle F E] [VectorBundle 𝕜 F E]

end TauCeti.Manifold

namespace Bundle.Trivialization

variable {𝕜 B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners 𝕜 EB HB) [TopologicalSpace B]
  [ChartedSpace HB B] (n : WithTop ℕ∞) [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContMDiffVectorBundle n F E IB]
  (e : Trivialization F (π F E)) [MemTrivializationAtlas e]

variable {IB n e}

end Bundle.Trivialization

namespace Bundle.Trivialization

variable {𝕜 B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] {ET : Type*} [NormedAddCommGroup ET] [NormedSpace 𝕜 ET]
  {HT : Type*} [TopologicalSpace HT] {IT : ModelWithCorners 𝕜 ET HT}
  [ChartedSpace HT (TotalSpace F E)] {n : WithTop ℕ∞} (e : Trivialization F (π F E))

end Bundle.Trivialization


namespace Bundle.Trivialization

open TopologicalSpace
open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V I]
  (e e' : Trivialization F (π F V)) [MemTrivializationAtlas e] [MemTrivializationAtlas e']
  {U : Opens M} (hU : (U : Set M) ⊆ e.baseSet) (hU' : (U : Set M) ⊆ e'.baseSet)

end Bundle.Trivialization

namespace Bundle.Trivialization

variable {𝕜 B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] {n : WithTop ℕ∞} [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContMDiffVectorBundle n F E IB]
  (e : Trivialization F (π F E)) [MemTrivializationAtlas e]

/-- **A `C^n` family of vectors of the model fibre, read through a trivialization, is a `C^n`
section.** Over any subset `U` of the base set of an atlas trivialization `e`, the section
`x ↦ e.symm x (u x)` is `C^n` when `u` is. -/
theorem contMDiffOn_section_symm {U : Set B} (hUe : U ⊆ e.baseSet) {u : B → F}
    (hu : ContMDiffOn IB 𝓘(𝕜, F) n u U) :
    ContMDiffOn IB (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (e.symm x (u x))) U :=
  (e.contMDiffOn_iff (fun _ hx ↦ e.mem_source.mpr (hUe hx))).mpr
    ⟨contMDiffOn_id, hu.congr fun x hx ↦ by rw [e.apply_mk_symm (hUe hx)]⟩

/-- A `C^n` family of model-fibre vectors, read through the linear inverse of an atlas
trivialization, is a `C^n` section on any subset of its base set. -/
theorem contMDiffOn_section_symmL {U : Set B} (hUe : U ⊆ e.baseSet)
    {u : B → F} (hu : ContMDiffOn IB 𝓘(𝕜, F) n u U) :
    ContMDiffOn IB (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (e.symmL 𝕜 x (u x))) U :=
  (e.contMDiffOn_section_symm hUe hu).congr fun x hx ↦ by
    rw [e.symmL_apply (hUe hx)]

/-- **A `C^n` family of vectors of the model fibre supported in the base set of a trivialization is
a global `C^n` section.** If the topological support of `u` lies in the base set of an atlas
trivialization `e`, the section `x ↦ e.symmL 𝕜 x (u x)`, which vanishes off the base set, is
`C^n` on all of `B`. -/
theorem contMDiff_section_symmL {u : B → F} (hu : ContMDiff IB 𝓘(𝕜, F) n u)
    (hue : tsupport u ⊆ e.baseSet) :
    ContMDiff IB (IB.prod 𝓘(𝕜, F)) n fun x ↦ TotalSpace.mk' F x (e.symmL 𝕜 x (u x)) := by
  refine contMDiff_of_locally_contMDiffOn fun x ↦ ?_
  by_cases hx : x ∈ e.baseSet
  · refine ⟨e.baseSet, e.open_baseSet, hx, ?_⟩
    exact e.contMDiffOn_section_symmL subset_rfl hu.contMDiffOn
  · -- Off the support of `u` the section is the zero section.
    refine ⟨(tsupport u)ᶜ, (isClosed_tsupport u).isOpen_compl, fun h ↦ hx (hue h), ?_⟩
    refine (Bundle.contMDiff_zeroSection 𝕜 E).contMDiffOn.congr fun y hy ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport hy, map_zero, zeroSection]

end Bundle.Trivialization

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {e : Trivialization F (π F V)} [MemTrivializationAtlas e]

/-- The section with constant coordinates `v` in a trivialization `e` is `C^n` on the base set of
`e`. -/
theorem contMDiffOn_symm_baseSet {n : WithTop ℕ∞} [ContMDiffVectorBundle n F V I] (v : F) :
    ContMDiffOn I (I.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F y (e.symm y v)) e.baseSet :=
  e.contMDiffOn_section_symm subset_rfl contMDiffOn_const

end TauCeti.Manifold

namespace Bundle.Trivialization

open Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {Z F : Type*} [TopologicalSpace Z] [TopologicalSpace F] {p : Z → B}

end Bundle.Trivialization

namespace TauCeti

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] {n : WithTop ℕ∞} [ContMDiffVectorBundle n F V 𝓘(𝕜, E)]

end TauCeti

namespace TauCeti

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) (n : WithTop ℕ∞) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I n M]
  (F₁ : Type*) [TopologicalSpace F₁] (E₁ : M → Type*) [TopologicalSpace (TotalSpace F₁ E₁)]
  [∀ x, TopologicalSpace (E₁ x)] [FiberBundle F₁ E₁]
  (F₂ : Type*) [TopologicalSpace F₂] (E₂ : M → Type*) [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ x, TopologicalSpace (E₂ x)] [FiberBundle F₂ E₂]

/-- **A chart over which two bundles are trivial.** At every point `x` of `M` there is a chart of
the maximal `C^n` atlas whose source contains `x` and lies in the base sets of the preferred
trivializations at `x` of two fibre bundles over `M`: restrict the preferred chart at `x` to the
intersection of these base sets. -/
theorem exists_mem_maximalAtlas_source_subset_baseSet (x : M) :
    ∃ e ∈ IsManifold.maximalAtlas I n M, x ∈ e.source ∧
      e.source ⊆ (trivializationAt F₁ E₁ x).baseSet ∧
        e.source ⊆ (trivializationAt F₂ E₂ x).baseSet := by
  have hopen :=
    (trivializationAt F₁ E₁ x).open_baseSet.inter (trivializationAt F₂ E₂ x).open_baseSet
  refine ⟨_, restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) hopen, ?_⟩
  rw [OpenPartialHomeomorph.restr_source' _ _ hopen]
  exact ⟨⟨mem_chart_source H x, FiberBundle.mem_baseSet_trivializationAt' x,
    FiberBundle.mem_baseSet_trivializationAt' x⟩, fun _ hy ↦ hy.2.1, fun _ hy ↦ hy.2.2⟩

end TauCeti

namespace TauCeti.Manifold

variable {𝕜 Q F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] {n : WithTop ℕ∞} [IsManifold I n M]
  [ContMDiffVectorBundle n F V I]

end TauCeti.Manifold

namespace Bundle.Trivialization

open Set
open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

/-- The scalar transition between holomorphic or smooth rank-one coordinates has the
regularity of the native bundle atlas. -/
theorem contMDiffOn_scalarCoordChange {n : ℕ∞ω}
    (e e' : Trivialization F (π F V)) [e.IsLinear 𝕜] [e'.IsLinear 𝕜]
    (q q' : F ≃L[𝕜] 𝕜)
    (he : e.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear B F IB n).maximalAtlas (TotalSpace F V))
    (he' : e'.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear B F IB n).maximalAtlas (TotalSpace F V)) :
    ContMDiffOn IB 𝓘(𝕜) n (e.scalarCoordChange e' q q') (e.baseSet ∩ e'.baseSet) := by
  have h := q'.contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_coordChangeL_of_mem_maximalAtlas he he').clm_apply
      (contMDiffOn_const (c := q.symm 1)))
  exact h.congr fun x _ ↦ by
    simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe] using
      e.scalarCoordChange_def e' q q' x

end Bundle.Trivialization

namespace Bundle.Trivialization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]

end Bundle.Trivialization

namespace TauCeti

end TauCeti
