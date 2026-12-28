/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/MFDeriv/Chart/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Manifold derivatives and regularity read in charts

A map `f : M → M'` with manifold derivative `f'` at `x'` becomes, in the extended charts centred at
any `x` and `y` whose sources contain `x'` and `f x'`, a map between model vector spaces. Its
Fréchet derivative within `range I` is `f'` conjugated by the derivatives of the two charts.
Mathlib's `mdifferentiableAt_iff_of_mem_source` records differentiability in such charts, but not
the value of the derivative. Change-of-variables arguments on a manifold need that value, because
they integrate the absolute Jacobian determinant of `f` read in fixed charts.

The preferred-chart identifications used here are in
`TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred`.

## Main results

* **Arbitrary charts on `C¹` and `C^n` manifolds**:
  - `TauCeti.hasFDerivWithinAt_extChartAt_coordChange`,
    `TauCeti.mfderivWithin_extChartAt_symm_of_subset`, and
    `TauCeti.tangentCoordChange_tangentCoordChange`: derivatives of coordinate changes, inverse
    charts on subsets, and inverse tangent coordinate changes.
  - `TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt`,
    `TauCeti.fderiv_comp_extChartAt_symm_injective`,
    `TauCeti.mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero`,
    `TauCeti.mvfderiv_eq_iff_fderiv_comp_extChartAt_symm_eq`,
    and `TauCeti.eventually_mfderiv_eq_zero_iff_extChartAt_symm`: compare differentials, zeros,
    injectivity, and critical points across arbitrary charts for maps into a normed space.
  - `TauCeti.fderivWithin_comp_extChartAt_symm`,
    `TauCeti.range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm_of_mem_source`,
    `ContMDiffOn.exists_forall_norm_mvfderiv_le_mul_norm`,
    `HasMFDerivAt.hasFDerivAt_extChartAt_comp`, `ContinuousAt.fderiv_extChartAt_comp_apply`, and
    `ContinuousAt.symmL_fderiv_extChartAt_comp_apply`: chart-coordinate derivatives and compact-set
    bounds for maps out of or into a manifold.
  - `TauCeti.tendsto_tangentBundle_mfderiv_of_tendsto_fderiv_extChartAt_comp`: convergence of
    `mfderiv` in the tangent bundle, at fixed or moving points, follows from convergence of the
    coordinate derivatives in one chart.
  - `HasMFDerivAt.hasFDerivWithinAt_of_mem_source`,
    `ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm`,
    `MDifferentiableAt.fderivWithin_extChartAt_target_apply`,
    `ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm_eq_zero_iff`, and
    `MDifferentiableAt.differentiableWithinAt_and_fderivWithin_extChartAt_comp_eq_zero`: coordinate
    derivatives within `range I` and zero-differential transfer for maps between `C¹` manifolds.
  - `ContMDiffAt.contDiffAt_extChartAt_comp_extChartAt_symm`,
    `ContMDiffOn.contDiffOn_extChartAt_comp`, `ContMDiff.contDiffOn_extChartAt_comp`,
    `TauCeti.contDiffAt_ext_coord_change`, `TauCeti.contDiffAt_ext_coord_change_extChartAt`, and
    `TauCeti.isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt`: `C^n` regularity of maps,
    coordinate changes, and open coordinate domains on `C^n` manifolds.
* **Self-model, composite, and `M × 𝕜` charts**:
  - `ContMDiffAt.contDiffAt_comp_chartAt_symm`, `MDifferentiableAt.differentiableAt_chartAt_comp`,
    `ContinuousAt.fderiv_chartAt_comp`, `TauCeti.mfderiv_chartAt_symm_self`,
    `TauCeti.fderiv_comp_chartAt_symm`, `TauCeti.mdifferentiableAt_of_differentiableAt_comp_symm`,
    `TauCeti.ker_mvfderiv_eq_ker_fderiv_comp_chartAt_symm`,
    `TauCeti.eventually_differentiableAt_chart_comp_of_eventually_mdifferentiableAt`, and
    `TauCeti.eventually_mdifferentiableAt_chart_symm_comp_of_eventually_differentiableAt`:
    regularity, derivatives, kernels, and product-chart differentiability for manifolds modelled on
    their model space.
  - `TauCeti.writtenInExtChartAt_chartAt_comp_eventuallyEq`, `TauCeti.hasMFDerivAt_chartAt_comp`,
    and `TauCeti.contMDiffAt_chartAt_comp`: preferred charts of a composite charted space read as
    the identity near their centre within `range I`.
  - `TauCeti.fderiv_comp_extChartAt_symm_apply_zero_one`,
    `TauCeti.deriv_prodMk_eventuallyEq_fderiv`, `ContMDiff.contMDiff_deriv_prodMk`, and
    `ContMDiff.continuous_deriv_prodMk`: derivatives along the scalar factor of `M × 𝕜` in
    coordinates and their `C^n` / continuity regularity.
* **Strict differentiability over `ℝ` or `ℂ`**: `ContMDiffAt.hasStrictFDerivAt_extChartAt_conj`
  gives strict differentiability of the preferred coordinate expression of a `C¹` map on a
  boundaryless manifold over an `RCLike` field.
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

/-! ### Derivatives in arbitrary charts of a `C¹` manifold -/

section C1Manifold

variable [IsManifold I 1 M]

namespace TauCeti

/-- On a subset of a chart overlap, the derivative of the extended coordinate change is its
Fréchet derivative within the full model range, including at boundary and corner points. -/
theorem hasFDerivWithinAt_extChartAt_coordChange (α β : M) {s : Set M}
    (hsub : s ⊆ (extChartAt I α).source ∩ (extChartAt I β).source) :
    ∀ y ∈ (extChartAt I α) '' s,
      HasFDerivWithinAt ((extChartAt I α).symm ≫ extChartAt I β)
        (fderivWithin 𝕜 (extChartAt I β ∘ (extChartAt I α).symm) (Set.range I) y)
        ((extChartAt I α) '' s) y := by
  rintro _ ⟨x, hx, rfl⟩
  exact (hasFDerivWithinAt_tangentCoordChange (I := I) (hsub hx)).mono
    fun _ ⟨_, _, hz⟩ ↦ hz ▸ mem_range_self _

end TauCeti

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace TauCeti

section SourceCharts

variable {f : M → F} {x y : M}

/-- At a point `y` of the source of the extended chart at `x`, the manifold derivative of a map
into a normed space is the Fréchet derivative of its coordinate expression
`f ∘ (extChartAt I x).symm` at the chart image of `y`, composed with the manifold derivative of
the chart, provided the coordinate expression is Fréchet differentiable there. The chart need not
be centred at `y`. -/
theorem mfderiv_eq_fderiv_comp_mfderiv_extChartAt (hy : y ∈ (extChartAt I x).source)
    (hg : DifferentiableAt 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y)) :
    mfderiv I 𝓘(𝕜, F) f y = (fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y)).comp
      (mfderiv I 𝓘(𝕜, E) (extChartAt I x) y) := by
  have he : HasMFDerivAt I 𝓘(𝕜, E) (extChartAt I x) y (mfderiv I 𝓘(𝕜, E) (extChartAt I x) y) :=
    (mdifferentiableAt_extChartAt (by simpa using hy)).hasMFDerivAt
  have hfeq : f =ᶠ[𝓝 y] (f ∘ (extChartAt I x).symm) ∘ extChartAt I x := by
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with z hz
    rw [Function.comp_apply, Function.comp_apply, (extChartAt I x).left_inv hz]
  exact ((hg.hasFDerivAt.hasMFDerivAt.comp y he).congr_of_eventuallyEq_abuse hfeq).mfderiv

/-- Read in a chart whose source contains `y`, a map into a normed space with differentiable
coordinate expression has zero manifold derivative at `y` exactly when that coordinate expression
has zero Fréchet derivative at the chart image of `y`. -/
theorem mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero
    (hy : y ∈ (extChartAt I x).source)
    (hg : DifferentiableAt 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y)) :
    mfderiv I 𝓘(𝕜, F) f y = 0 ↔
      fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y) = 0 := by
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt hy
  rw [mfderiv_eq_fderiv_comp_mfderiv_extChartAt hy hg, ← hL]
  -- `TangentSpace 𝓘(𝕜, E) _` and `TangentSpace 𝓘(𝕜, F) _` unfold to `E` and `F`.
  exact ContinuousLinearMap.comp_continuousLinearEquiv_eq_zero_iff _ L

end SourceCharts

/-- The derivative of a model-valued map in an arbitrary preferred chart is its actual
manifold derivative composed with the inverse tangent chart. Both sides vanish when the map is not
differentiable at the point. -/
theorem fderivWithin_comp_extChartAt_symm {f : M → F} {x : M} (α : M)
    (hx : x ∈ (extChartAt I α).source) :
    fderivWithin 𝕜 (f ∘ (extChartAt I α).symm) (range I) (extChartAt I α x) =
      -- `TangentSpace I x` and `TangentSpace 𝓘(𝕜, F) (f x)` unfold to `E` and `F`.
      (mfderiv I 𝓘(𝕜, F) f x ∘L tangentCoordChange I α x x : E →L[𝕜] F) := by
  have hx' : x ∈ (chartAt H α).source := by simpa only [extChartAt_source] using hx
  by_cases hf : MDifferentiableAt I 𝓘(𝕜, F) f x
  · have ht := (extChartAt I α).map_source hx
    have h := mfderiv_comp_mfderivWithin (I := 𝓘(𝕜, E)) (I' := I) (I'' := 𝓘(𝕜, F))
      (extChartAt I α x) (by simpa only [(extChartAt I α).left_inv hx] using hf)
      (mdifferentiableWithinAt_extChartAt_symm ht)
      (I.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range α ht)
        |>.uniqueMDiffWithinAt)
    -- The tangent spaces `TangentSpace 𝓘(𝕜, E) _` and `TangentSpace 𝓘(𝕜, F) _` unfold to `E` / `F`.
    rwa [(extChartAt I α).left_inv hx, ← TangentBundle.symmL_trivializationAt hx',
      TangentBundle.symmL_trivializationAt_eq_core hx', mfderivWithin_eq_fderivWithin] at h
  · -- Off the differentiable locus both sides are `0`.
    have hiff : MDifferentiableAt I 𝓘(𝕜, F) f x ↔ DifferentiableWithinAt 𝕜
        (f ∘ (extChartAt I α).symm) (range I) (extChartAt I α x) :=
      (mdifferentiableAt_iff_source_of_mem_source hx').trans
        mdifferentiableWithinAt_iff_differentiableWithinAt
    rw [fderivWithin_zero_of_not_differentiableWithinAt (mt hiff.mpr hf),
      mfderiv_zero_of_not_mdifferentiableAt hf]
    exact (ContinuousLinearMap.zero_comp _).symm

end TauCeti

namespace TauCeti

end TauCeti

end NormedSpace

section BetweenManifolds

variable [IsManifold I' 1 M']

/-- Read in the extended charts at `x` and `y`, a map with manifold derivative `f'` at `x'` has
Fréchet derivative within `range I` equal to `f'` pre- and post-composed with the derivatives of
the inverse chart at `x` and of the chart at `y`. The charts need only contain `x'` and `f x'` in
their sources; they need not be centred there. -/
theorem HasMFDerivAt.hasFDerivWithinAt_of_mem_source {f : M → M'} {x x' : M} {y : M'}
    {f' : TangentSpace I x' →L[𝕜] TangentSpace I' (f x')} (hf : HasMFDerivAt I I' f x' f')
    (hx : x' ∈ (chartAt H x).source) (hy : f x' ∈ (chartAt H' y).source) :
    HasFDerivWithinAt (extChartAt I' y ∘ f ∘ (extChartAt I x).symm)
      (mfderiv I' 𝓘(𝕜, E') (extChartAt I' y) (f x') ∘L f' ∘L
        mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) (extChartAt I x x') :
          E →L[𝕜] E')
      (range I) (extChartAt I x x') := by
  have hx' : x' ∈ (extChartAt I x).source := by rwa [extChartAt_source]
  have hsymm := (mdifferentiableWithinAt_extChartAt_symm
    ((extChartAt I x).map_source hx')).hasMFDerivWithinAt
  -- Both remaining derivatives are taken at `(extChartAt I x).symm (extChartAt I x x') = x'`.
  have hf' : HasMFDerivAt I I' f ((extChartAt I x).symm (extChartAt I x x')) f' := by
    rwa [(extChartAt I x).left_inv hx']
  have hchart : HasMFDerivAt I' 𝓘(𝕜, E') (extChartAt I' y)
      (f ((extChartAt I x).symm (extChartAt I x x')))
      (mfderiv I' 𝓘(𝕜, E') (extChartAt I' y) (f x')) := by
    rw [(extChartAt I x).left_inv hx']
    exact (mdifferentiableAt_extChartAt hy).hasMFDerivAt
  exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    ((hchart.comp _ hf').comp_hasMFDerivWithinAt _ hsymm)

end BetweenManifolds

end C1Manifold

/-! ### Higher regularity in arbitrary charts of a `C^n` manifold -/

section CnManifold

variable {n : WithTop ℕ∞} [IsManifold I n M]

namespace TauCeti

end TauCeti

end CnManifold

/-! ### Manifolds modelled on their own model space -/

section SelfModel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]

/-- On a manifold modelled on its model space, the preferred-chart coordinate expression of a
`C^n` map into a normed space is `C^n` at the chart image of the point. -/
theorem ContMDiffAt.contDiffAt_comp_chartAt_symm {g : N → F} {z : N} {n : WithTop ℕ∞}
    (hg : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, F) n g z) :
    ContDiffAt 𝕜 n (g ∘ (chartAt E z).symm) (chartAt E z z) := by
  simpa only [TauCeti.extChartAt_model_symm_eq_chartAt_symm,
    TauCeti.extChartAt_model_apply_eq_chartAt_apply] using
    hg.contDiffAt_comp_extChartAt_symm

namespace TauCeti

/-- On a manifold modelled on its model space, the derivative of the preferred-chart coordinate
expression is the vector-valued manifold derivative. Both sides are `0` when the map is not
differentiable at the point. -/
theorem fderiv_comp_chartAt_symm {g : N → F} {z : N} :
    fderiv 𝕜 (g ∘ (chartAt E z).symm) (chartAt E z z) = mvfderiv 𝓘(𝕜, E) g z := by
  rw [mvfderiv_eq_fderiv_comp_extChartAt_symm,
    extChartAt_model_symm_eq_chartAt_symm, extChartAt_model_apply_eq_chartAt_apply]

/-- On a manifold modelled on its model space, a map into a normed space whose coordinate
expression in a chart of the `C¹` maximal atlas is differentiable at a coordinate is manifold
differentiable at the corresponding point. -/
theorem mdifferentiableAt_of_differentiableAt_comp_symm {g : N → F} {e : OpenPartialHomeomorph N E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 N) {w : E} (hw : w ∈ e.target)
    (hg : DifferentiableAt 𝕜 (g ∘ e.symm) w) :
    MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, F) g (e.symm w) := by
  rw [← e.right_inv hw] at hg
  refine (hg.mdifferentiableAt.comp _
    (mdifferentiableAt_of_mem_maximalAtlas he (e.map_target hw))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds (e.map_target hw)] with y hy
  simp only [Function.comp_apply, e.left_inv hy]

section ProductCharts

open Filter

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace 𝕜 K]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace F N']
  {P : Type*} [TopologicalSpace P] [ChartedSpace K P]

end ProductCharts

end TauCeti

end SelfModel

/-! ### Preferred charts of a composite charted space -/

section CompositeCharts

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {N : Type*} [TopologicalSpace N] [ChartedSpace X N]

end TauCeti

end CompositeCharts

/-! ### The derivative along the scalar factor of `M × 𝕜` -/

section TimeDerivative

open Filter

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M × 𝕜 → F}

namespace TauCeti

end TauCeti

variable [I.Boundaryless]

end TimeDerivative

end NontriviallyNormedField

/-! ### Strict differentiability over `ℝ` or `ℂ` -/

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

end RCLike
