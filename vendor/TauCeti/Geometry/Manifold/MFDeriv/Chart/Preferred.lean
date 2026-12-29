/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/MFDeriv/Chart/Preferred.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Geometry.Manifold.ExtChartAt
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Differentiability in preferred charts and charts of the maximal atlas

For a map into a normed space on a boundaryless manifold, the coordinate expression in the
preferred extended chart at `x` is an honest function on the model space, `C^n` or differentiable
whenever `f` is, and its Fréchet derivative at the chart image of `x` is the vector-valued
manifold derivative `mvfderiv I f x`. This is how critical points defined through the preferred
chart, as in Morse theory, are identified with the zeros of `mvfderiv`.

## Main results

* **Preferred charts without atlas smoothness**:
  - `ContinuousAt.hasMFDerivAt_of_writtenInExtChartAt_eventuallyEq` and
    `TauCeti.Manifold.hasMFDerivAt_of_hasFDerivWithinAt_extChartAt_target`: infer `HasMFDerivAt`
    from local linearity or a Fréchet derivative on the chart target (including corners).
  - `ContDiffAt.contMDiffAt_extChartAt_symm_comp_extChartAt` and
    `ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint`: transfer `C^n` regularity
    between model spaces and manifolds (into a boundaryless target, or at an interior point).
  - `TauCeti.Manifold.mdifferentiableAt_iff_of_chartAt_eq` and
    `TauCeti.Manifold.mfderiv_eq_of_chartAt_eq`: differentiability and `mfderiv` at a point depend
    only on its preferred chart.
  - `TauCeti.hasMFDerivAt_extChartAt_self`, `TauCeti.mfderiv_extChartAt_eq_id`, and
    `TauCeti.hasMFDerivAt_extChartAt_symm_self`: the preferred extended chart (and, without
    boundary, its inverse) has the identity as its derivative at its centre.
  - `TauCeti.mvfderiv_extChartAt_comp_apply_self`: hence a map read in the preferred chart at the
    image of `x` has derivative `mfderiv` at `x`.
  - `HasMFDerivAt.hasFDerivAt_extChartAt_comp_of_eq`: a map from a normed space, read in the
    extended chart centred at its value, has its manifold derivative as ordinary derivative.
  - `TauCeti.writtenInExtChartAt_self_eq` and `MDifferentiableAt.mfderiv_eq_fderivWithin_self`: a
    map of model spaces reads in charts as `I' ∘ g ∘ I.symm`, with `mfderiv` its derivative on
    `range I`.
  - `MDifferentiableAt.mfderiv_eq_mfderivWithin_comp_extChartAt_symm`: `mfderiv` at `x` is the
    derivative on `range I` of the map read through the inverse extended chart at `x`.
* **Charts of the maximal atlas**:
  - `TauCeti.mdifferentiable_of_mem_maximalAtlas` and `TauCeti.isInvertible_mvfderiv_extend`:
    differentiability and invertibility of the differential for charts of the `C¹` maximal atlas.
  - `ModelWithCorners.det_fderiv_extendCoordChange_ne_zero`,
    `OpenPartialHomeomorph.mdifferentiableAt_extend_symm_of_mem_interior`,
    `OpenPartialHomeomorph.mfderivWithin_extend_symm_of_mem_interior`, and
    `OpenPartialHomeomorph.contDiffOn_extend_comp`: nonvanishing Jacobian determinant, interior
    differentiability, and `C^n` coordinate-expression regularity on chart overlaps.
  - `OpenPartialHomeomorph.hasMFDerivAt_extend_symm_comp_add`: composing the inverse chart
    with an affine map of derivative `dψ ∘ P` through the chart of `x` recovers derivative `P`.
* **Boundaryless manifolds**:
  - `ContMDiffAt.contDiffAt_writtenInExtChartAt`,
    `MDifferentiableAt.differentiableAt_writtenInExtChartAt`,
    `MDifferentiableAt.mfderiv_eq_fderiv_extChartAt_conj`,
    `MDifferentiableAt.fderiv_writtenInExtChartAt`, and
    `MDifferentiableAt.tangentSpaceCastModel_mfderiv_apply`: regularity and derivative formulas
    for maps between manifolds in preferred extended charts, with product-chart forms
    `ContMDiffAt.contDiffAt_comp_prod_extChartAt_symm` and
    `MDifferentiableAt.differentiableAt_comp_prod_extChartAt_symm`.
  - `TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm`,
    `TauCeti.contMDiffAt_iff_contDiffAt_comp_extend_symm`,
    `ContMDiffAt.contDiffAt_comp_extChartAt_symm`,
    `ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_mem_target`,
    `MDifferentiableAt.differentiableAt_comp_extChartAt_symm`, and
    `TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm`: `C^n` and
    differentiability equivalences for maps into a normed space in preferred or maximal-atlas
    charts.
  - `TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm`,
    `TauCeti.mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm`,
    `TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero`,
    `TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero`,
    `TauCeti.mvfderiv_comp_tangentSpaceCastModel_symm`,
    `TauCeti.mvfderiv_apply_eq_fderiv_comp_extChartAt_symm`,
    `TauCeti.range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm`, and
    `TauCeti.injective_fderiv_comp_extChartAt_symm_iff`: identify `mvfderiv` with the Fréchet
    derivative of the coordinate expression and transfer zeros, range, and injectivity.
-/

public section

open Set
open scoped Manifold Topology

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-! ### Preferred charts without atlas smoothness assumptions -/

/-- At an interior point `x`, a map into a normed space which is `C^n` at `x` has a `C^n`
coordinate expression in the preferred extended chart at `x`. This is the interior-point
counterpart of `ContMDiffAt.contDiffAt_comp_extChartAt_symm`, which assumes a boundaryless
manifold. -/
theorem ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F} {x : M} {n : WithTop ℕ∞}
    (hf : ContMDiffAt I 𝓘(𝕜, F) n f x) (hx : I.IsInteriorPoint x) :
    ContDiffAt 𝕜 n (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  -- At an interior point the range of `I` is a neighbourhood of the chart image of `x`.
  contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_iff_source.mp hf).contMDiffAt (mem_interior_iff_mem_nhds.mp hx))

namespace TauCeti.Manifold

omit [ChartedSpace H M] in
/-- The preferred chart at a point determines manifold differentiability there, independently of
the rest of the atlas. -/
theorem mdifferentiableAt_iff_of_chartAt_eq {c c' : ChartedSpace H M} (f : M → M') (x : M)
    (h : c.chartAt x = c'.chartAt x) :
    (letI := c; MDifferentiableAt I I' f x) ↔ (letI := c'; MDifferentiableAt I I' f x) := by
  simp only [mdifferentiableAt_iff, writtenInExtChartAt, extChartAt, chartAt, h]

omit [ChartedSpace H M] in
/-- Changing the source atlas while retaining its preferred chart at a point preserves the manifold
derivative there for maps to any charted target. -/
theorem mfderiv_eq_of_chartAt_eq {c c' : ChartedSpace H M} (f : M → M') (x : M)
    (h : c.chartAt x = c'.chartAt x) :
    (letI := c; mfderiv I I' f x) = (letI := c'; mfderiv I I' f x) := by
  have hd := mdifferentiableAt_iff_of_chartAt_eq (I := I) (I' := I') f x h
  let _ : ChartedSpace H M := c
  by_cases hf : (letI := c; MDifferentiableAt I I' f x)
  · have hleft : (letI := c; mfderiv I I' f x) = _ := hf.mfderiv
    let _ : ChartedSpace H M := c'
    have hright : (letI := c'; mfderiv I I' f x) = _ := (hd.mp hf).mfderiv
    apply hleft.trans
    apply Eq.trans ?_ hright.symm
    simp only [writtenInExtChartAt, extChartAt, chartAt, h]
    -- The tangent-space implementation casts are independent of the chosen atlas.
    rfl
  · have hleft : (letI := c; mfderiv I I' f x) = 0 := mfderiv_zero_of_not_mdifferentiableAt hf
    let _ : ChartedSpace H M := c'
    exact hleft.trans (mfderiv_zero_of_not_mdifferentiableAt (hd.not.mp hf)).symm

end TauCeti.Manifold

namespace TauCeti

/-! ### Charts of the maximal atlas -/

/-- `mdifferentiable_of_mem_atlas` for the maximal atlas: a chart of the `C^1` maximal atlas is
differentiable on its source, and its inverse on its target. -/
theorem mdifferentiable_of_mem_maximalAtlas {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) : e.MDifferentiable I I :=
  ⟨fun _ hy ↦ (mdifferentiableAt_of_mem_maximalAtlas he hy).mdifferentiableWithinAt,
    fun _ hz ↦ (mdifferentiableAt_symm_of_mem_maximalAtlas he hz).mdifferentiableWithinAt⟩

/-- The derivative of an extended chart of the `C¹` maximal atlas, read as a map into the model
space, is invertible at every point of the chart source. -/
theorem isInvertible_mvfderiv_extend {x : M} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (hx : x ∈ e.source) :
    (mvfderiv I (e.extend I) x).IsInvertible := by
  -- `mvfderiv` is `mfderiv` followed by `fromTangentSpace`; both factors are invertible.
  unfold mvfderiv
  exact ContinuousLinearMap.IsInvertible.comp ⟨NormedSpace.fromTangentSpace (e.extend I x), rfl⟩
    (isInvertible_mfderiv_extend he hx)

end TauCeti

section MaximalAtlasExtend

open scoped ContDiff

end MaximalAtlasExtend

/-! ### Maps on a boundaryless manifold -/

section Boundaryless

variable [I.Boundaryless]

/-- On a boundaryless source, a map between manifolds which is `C^n` at `x` has a `C^n` coordinate
expression in the extended charts at `x` and at `g x`. -/
theorem ContMDiffAt.contDiffAt_writtenInExtChartAt {n : WithTop ℕ∞} {g : M → M'} {x : M}
    (hg : ContMDiffAt I I' n g x) :
    ContDiffAt 𝕜 n (writtenInExtChartAt I I' x g) (extChartAt I x x) := by
  simpa only [writtenInExtChartAt, I.range_eq_univ, contDiffWithinAt_univ] using
    (contMDiffAt_iff.1 hg).2

section NormedTarget

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F} {x : M}

namespace TauCeti

/-- On a boundaryless manifold, a map into a normed space is `C^n` at `x` exactly when its
coordinate expression in the preferred extended chart at `x` is `C^n` at the chart image of `x`. -/
theorem contMDiffAt_iff_contDiffAt_comp_extChartAt_symm {n : WithTop ℕ∞} :
    ContMDiffAt I 𝓘(𝕜, F) n f x ↔
      ContDiffAt 𝕜 n (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  rw [contMDiffAt_iff_source, ModelWithCorners.Boundaryless.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]

/-- On a boundaryless manifold, a map into a normed space is `C^n` at `x` exactly when its
coordinate expression in a chart of the `C^n` maximal atlas containing `x` is `C^n` at the chart
image of `x`. -/
theorem contMDiffAt_iff_contDiffAt_comp_extend_symm {n : WithTop ℕ∞}
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I n M)
    (hx : x ∈ e.source) :
    ContMDiffAt I 𝓘(𝕜, F) n f x ↔ ContDiffAt 𝕜 n (f ∘ (e.extend I).symm) (e.extend I x) := by
  rw [← contMDiffWithinAt_univ, contMDiffWithinAt_iff_source_of_mem_maximalAtlas he hx,
    preimage_univ, univ_inter, ModelWithCorners.Boundaryless.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]

/-- On a boundaryless manifold, the differential of a map into a normed space vanishes exactly
when the derivative of its coordinate expression in a chart of the `C¹` maximal atlas containing
`x` vanishes at the chart image of `x`. Both sides are `0` when the map is not differentiable
at `x`. -/
theorem mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M) (hx : x ∈ e.source) :
    mvfderiv I f x = 0 ↔ fderiv 𝕜 (f ∘ (e.extend I).symm) (e.extend I x) = 0 := by
  have hiff : MDifferentiableAt I 𝓘(𝕜, F) f x ↔
      DifferentiableAt 𝕜 (f ∘ (e.extend I).symm) (e.extend I x) := by
    have h := mdifferentiableWithinAt_iff_source_of_mem_maximalAtlas (s := univ) (f := f)
      (I' := 𝓘(𝕜, F)) he hx
    rwa [preimage_univ, univ_inter, ModelWithCorners.Boundaryless.range_eq_univ,
      mdifferentiableWithinAt_univ, mdifferentiableWithinAt_univ,
      mdifferentiableAt_iff_differentiableAt] at h
  by_cases hf : MDifferentiableAt I 𝓘(𝕜, F) f x
  swap
  · rw [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hf,
      fderiv_zero_of_not_differentiableAt (mt hiff.mpr hf), ContinuousLinearMap.comp_zero]
    exact iff_of_true rfl rfl
  have hg := hiff.mp hf
  have hfg : f =ᶠ[𝓝 x] (f ∘ (e.extend I).symm) ∘ e.extend I := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [Function.comp_apply, Function.comp_apply, (e.extend I).left_inv (by rwa [e.extend_source])]
  have hcomp : mvfderiv I f x = mvfderiv I ((f ∘ (e.extend I).symm) ∘ e.extend I) x := by
    simp only [mvfderiv, hfg.mfderiv_eq]
    -- The two sides differ only in the point indexing the tangent space of `F`, which is `F`.
    rfl
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extend he hx
  rw [hcomp, mvfderiv_comp_of_eq hg.mdifferentiableAt
    ((e.contMDiffAt_extend he hx).mdifferentiableAt one_ne_zero) rfl, mvfderiv_eq_fderiv, ← hL]
  -- `NormedSpace.fromTangentSpace` is definitionally the identity on `E`, and
  -- `TangentSpace 𝓘(𝕜, E) _` unfolds to `E`.
  exact ContinuousLinearMap.comp_continuousLinearEquiv_eq_zero_iff _ L

end TauCeti

/-- On a boundaryless manifold, a map into a normed space which is `C^n` at `x` has a `C^n`
coordinate expression in the preferred extended chart at `x`. -/
theorem ContMDiffAt.contDiffAt_comp_extChartAt_symm {n : WithTop ℕ∞}
    (hf : ContMDiffAt I 𝓘(𝕜, F) n f x) :
    ContDiffAt 𝕜 n (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.mp hf

/-- On a boundaryless manifold, a map into a normed space which is differentiable at `x` has a
differentiable coordinate expression in the preferred extended chart at `x`. -/
theorem MDifferentiableAt.differentiableAt_comp_extChartAt_symm
    (hf : MDifferentiableAt I 𝓘(𝕜, F) f x) :
    DifferentiableAt 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  simpa [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ] using
    hf.mdifferentiableWithinAt.differentiableWithinAt_comp_extChartAt_symm (s := Set.univ)

namespace TauCeti

/-- On a boundaryless manifold, a map into a normed space is differentiable at `x` exactly when
its coordinate expression in the preferred extended chart is differentiable at the chart image
of `x`. -/
theorem mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm :
    MDifferentiableAt I 𝓘(𝕜, F) f x ↔
      DifferentiableAt 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  refine ⟨MDifferentiableAt.differentiableAt_comp_extChartAt_symm, fun h ↦ ?_⟩
  refine (mdifferentiableAt_iff _ _).2 ⟨?_, ?_⟩
  · -- Near `x`, the map is its coordinate expression composed with the chart.
    exact (h.continuousAt.comp (continuousAt_extChartAt x)).congr
      (comp_extChartAt_symm_comp_extChartAt_eventuallyEq f x)
  · rwa [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ,
      writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp]

/-- On a boundaryless manifold, the vector-valued manifold derivative of a map into a normed space
is the Fréchet derivative of its coordinate expression in the preferred extended chart. Both sides
are `0` when the map is not differentiable at the point. -/
theorem mvfderiv_eq_fderiv_comp_extChartAt_symm :
    mvfderiv I f x = fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  by_cases hf : MDifferentiableAt I 𝓘(𝕜, F) f x
  · rw [hf.mvfderiv, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ,
      writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp]
  · rw [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hf, fderiv_zero_of_not_differentiableAt
      (mt mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.mpr hf)]
    rfl

end TauCeti

end NormedTarget

end Boundaryless

end NontriviallyNormedField
