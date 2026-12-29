/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/MFDeriv/ModelChart.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.TangentCone.Chart
import TauCeti.Geometry.Manifold.ContMDiff.Groupoid
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Calculus in the charts of a manifold modelled on its own model space

Let `M` be a manifold modelled on a normed space `E` over `𝕜` with the trivial model `𝓘(𝕜, E)`, so
that a chart `e` of the maximal atlas is an honest map `M → E`. If `f = h ∘ e` on the source of `e`
for a map `f : M → F` into a normed space `F`, then the differential of `f` is the Fréchet
derivative of `h` composed with the derivative of the chart, which is invertible, so the
differential of `f` vanishes at a point in the source of `e` if and only if the Fréchet derivative
of `h` vanishes at its image under `e`. This file records these facts and their consequences in the
preferred chart: the coordinate expression of a `C^n` map is `C^n`, the differential of a
differentiable map vanishes at a point if and only if the Fréchet derivative of its coordinate
expression vanishes there, and the points where the differential of a `C^1` map is nonzero form an
open set.

## Main results

* `TauCeti.mfderiv_eq_fderiv_comp_of_eqOn`: `df_y = dh_{e y} ∘ de_y` where `f = h ∘ e`.
* `TauCeti.mvfderiv_apply_eq_fderiv_comp_symm`: the chain rule through a chart of the maximal
  atlas, `dg_y v = d(g ∘ e⁻¹)_{e y} (de_y v)`.
* `TauCeti.mvfderiv_mfderiv_apply_of_eqOn`: if `e ∘ ι = G ∘ c` for a chart `c` of the source of
  `ι`, then `de (dι_y v) = dG_{c y} (dc_y v)`.
* `TauCeti.isInvertible_mfderiv_chart`: the derivative of a chart of the `C^1` maximal atlas is
  invertible, and so is the derivative of its inverse (`TauCeti.isInvertible_mfderiv_chart_symm`)
  and the derivative read in the model space (`TauCeti.isInvertible_mvfderiv_chart`).
* `TauCeti.mfderiv_chart_symm_apply_eq_symm_apply`: the derivative of the inverse chart inverts the
  derivative of the chart, and `TauCeti.continuousOn_mk_mfderiv_chart_symm`: the tangent vector
  which a chart reads as a fixed vector of the model space varies continuously along its source.
* `TauCeti.hasMFDerivAt_iff_hasFDerivAt_comp_chartAt_symm`: a map into a normed space has a given
  derivative if and only if its expression in the preferred chart does.
* `TauCeti.contDiffAt_symm_trans_of_mem_maximalAtlas`: a transition map between two charts of the
  `C^n` maximal atlas is `C^n` at every point of its source
  (`TauCeti.contDiffOn_symm_trans_of_mem_maximalAtlas`: on its source), and
  `TauCeti.contDiffAt_symm_trans_symm_of_mem_maximalAtlas`: its inverse is `C^n` on its target.
* `TauCeti.exists_hasFDerivAt_symm_trans`: such a transition map, for `n ≠ 0`, has an invertible
  derivative at each point of its source, which is strict over `ℝ` or `ℂ`
  (`TauCeti.exists_hasStrictFDerivAt_symm_trans`), so the determinant of its derivative is nonzero
  (`TauCeti.det_fderiv_symm_trans_ne_zero`), and the inverse of its derivative is `C^m` for
  `m + 1 ≤ n` (`TauCeti.contDiffAt_ringInverse_fderiv_symm_trans`).
* `TauCeti.exists_hasFDerivAt_symm_trans_of_mem_atlas`: the same when the first chart is in the
  atlas, which avoids needing `IsManifold` to know that it lies in the maximal atlas; it rests on
  `TauCeti.contDiffAt_of_mem_contDiffGroupoid`.
* `TauCeti.fderiv_symm_trans_comp_eq`: the chain rule for transitions between open partial
  homeomorphisms into the model space, read through the preferred chart.
* `TauCeti.trans_mem_maximalAtlas_of_contDiffAt`: a chart of the `C^n` maximal atlas followed by a
  `C^n` chart of the model space with `C^n` inverse is again in the maximal atlas.
* `TauCeti.exists_trans_mem_maximalAtlas_of_contDiffOn`: in particular, so is a chart of the
  maximal atlas followed by a `C^n` partial diffeomorphism between other normed spaces, conjugated
  by linear isomorphisms and composed with a translation.
* `TauCeti.mfderiv_eq_zero_iff_of_eqOn`: on the source of `e`, the differential of `f` vanishes at
  `y` if and only if the Fréchet derivative of `h` vanishes at `e y`.
* `TauCeti.isOpen_setOf_mfderiv_ne_zero`: the points where the differential of a `C^1` map is
  nonzero form an open set.
* `TauCeti.toDual_symm_comp_inverse_mvfderiv`: on a manifold modelled on a real Hilbert space, the
  frequency in a chart `e₂` of the covector `⟪η, ·⟫ ∘ de₁_x` read in a chart `e₁` is the image of
  `η` under the inverse adjoint of the derivative of the transition `e₂ ∘ e₁⁻¹`, the
  transformation law of covectors; and
  `TauCeti.innerSL_toDual_symm_comp_inverse_mvfderiv`: a covector `ξ ∈ T*ₓM` is `⟪η, ·⟫ ∘ de_x`
  for the frequency `η` dual to `ξ ∘ (de_x)⁻¹`, which is nonzero when `ξ` is
  (`TauCeti.toDual_symm_comp_inverse_mvfderiv_ne_zero`).
* `TauCeti.innerSL_adjoint_ringInverse_comp_mvfderiv`: the same transformation law for the
  covector `⟪η, ·⟫ ∘ de` itself, which is `⟪(dτ⁻¹)† η, ·⟫ ∘ de'` for the transition `τ = e' ∘ e⁻¹`.
* `TauCeti.exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_rpow_le`: on a compact set in the
  sources of two charts, every real power of the frequency in one chart of a covector with unit
  frequency in the other is bounded.
* `TauCeti.toDual_symm_mvfderiv_comp_inverse_eq_gradient`: the frequency dual to the differential
  `df_x` read in a chart `e` is the gradient of `f ∘ e⁻¹` at `e x`.
* `TauCeti.adjoint_ringInverse_fderiv_comp_symm_eq_one`: the inverse adjoint of the derivative of
  the transition from a chart to itself is the identity on the chart target.
* `OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff`: in an open partial
  homeomorphism `c` into a real Hilbert space, smooth with smooth inverse, a covector at a point of
  the source is read as zero exactly when it is zero.
* `OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_toDual_comp_mfderiv`,
  `OpenPartialHomeomorph.toDual_toDual_symm_comp_mfderiv_symm_comp_mfderiv`: in such a `c`,
  reading covectors at a point of the source is inverse to `v ↦ ⟪v, ·⟫ ∘ D c`.
* `OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm`: for a map `f` read in
  open partial homeomorphisms `c`, `c'` into real Hilbert spaces, the transpose of the derivative of
  `c' ∘ f ∘ c⁻¹` pulls a covector `η` read in `c'` back to `η ∘ df` read in `c`.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

section Chart

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → F} {e : OpenPartialHomeomorph M E} {h : E → F}

/-- If `f = h ∘ e` on the source of a chart `e` of the `C^1` maximal atlas, then
`df_y = dh_{e y} ∘ de_y`. -/
theorem mfderiv_eq_fderiv_comp_of_eqOn (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M)
    (hfh : EqOn f (h ∘ e) e.source) {y : M} (hy : y ∈ e.source) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f y =
      (fderiv 𝕜 h (e y) : E →L[𝕜] F).comp (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e y) := by
  have hev : f =ᶠ[𝓝 y] h ∘ e := Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hy) hfh
  by_cases hh : DifferentiableAt 𝕜 h (e y)
  · rw [hev.mfderiv_eq,
      mfderiv_comp y hh.mdifferentiableAt (mdifferentiableAt_of_mem_maximalAtlas he hy),
      mfderiv_eq_fderiv]
    -- `EventuallyEq.mfderiv_eq` inserts `tangentSpaceCast` between the tangent spaces of `F` at
    -- `f y` and at `h (e y)`, which are both `F`, so the cast is the identity.
    rfl
  -- If `h` is not differentiable at `e y`, then `f` is not differentiable at `y` either, and both
  -- sides vanish by convention.
  have hf : ¬MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, F) f y := fun hfd ↦ hh <| by
    have hsymm := mdifferentiableAt_symm_of_mem_maximalAtlas he (e.map_source hy)
    have hfd' : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, F) f (e.symm (e y)) := by rwa [e.left_inv hy]
    refine (mdifferentiableAt_iff_differentiableAt.1
      (hfd'.comp (e y) hsymm)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds (e.map_source hy)] with w hw
    simp only [comp_apply]
    exact (congrArg h (e.right_inv hw)).symm.trans (hfh (e.map_target hw)).symm
  rw [mfderiv_zero_of_not_mdifferentiableAt hf, fderiv_zero_of_not_differentiableAt hh]
  exact (ContinuousLinearMap.zero_comp _).symm

/-- `isInvertible_mfderiv_extend` for a chart of the `C^1` maximal atlas of a manifold modelled on
its own model space, where the extended chart is the chart itself. -/
theorem isInvertible_mfderiv_chart (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M)
    {y : M} (hy : y ∈ e.source) : (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e y).IsInvertible := by
  have := isInvertible_mfderiv_extend he hy
  have hext : (e.extend 𝓘(𝕜, E) : M → E) = e := by ext z; simp
  rwa [hext] at this

/-- The derivative of a chart of the `C^1` maximal atlas of a manifold modelled on its own model
space, read in the model space, is invertible at every point of the chart source. -/
theorem isInvertible_mvfderiv_chart (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M)
    {y : M} (hy : y ∈ e.source) : (mvfderiv 𝓘(𝕜, E) e y).IsInvertible := by
  -- `mvfderiv` is `mfderiv` followed by `fromTangentSpace`; both factors are invertible.
  unfold mvfderiv
  exact ContinuousLinearMap.IsInvertible.comp ⟨NormedSpace.fromTangentSpace (e y), rfl⟩
    (isInvertible_mfderiv_chart he hy)

/-- Where `f = h ∘ e` on the source of a chart `e` of the `C^1` maximal atlas, the differential of
`f` vanishes at `y` in the source if and only if the Fréchet derivative of `h` vanishes at `e y`. -/
theorem mfderiv_eq_zero_iff_of_eqOn (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M)
    (hfh : EqOn f (h ∘ e) e.source) {y : M} (hy : y ∈ e.source) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f y = 0 ↔ fderiv 𝕜 h (e y) = 0 := by
  rw [mfderiv_eq_fderiv_comp_of_eqOn he hfh hy]
  have hinv := isInvertible_mfderiv_chart he hy
  constructor
  · intro h0
    ext v
    have hw := DFunLike.congr_fun h0 ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e y).inverse v)
    have hv : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e y ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e y).inverse v) = v :=
      hinv.self_apply_inverse v
    exact (congrArg (fderiv 𝕜 h (e y)) hv).symm.trans hw
  · intro h0
    rw [h0]
    exact ContinuousLinearMap.zero_comp _

end Chart

section MaximalAtlas

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : WithTop ℕ∞}
  {q : OpenPartialHomeomorph M E}

/-- A transition map `q.symm.trans q'` between two charts of the maximal atlas is `C^n` at every
point of its source. -/
theorem contDiffAt_symm_trans_of_mem_maximalAtlas {q' : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    {z : E} (hz : z ∈ (q.symm.trans q').source) : ContDiffAt 𝕜 n (q.symm.trans q') z :=
  contDiffAt_of_mem_contDiffGroupoid (IsManifold.compatible_of_mem_maximalAtlas hq hq') hz

/-- A transition map `q.symm.trans q'` between two charts of the maximal atlas is `C^n` on its
source. -/
theorem contDiffOn_symm_trans_of_mem_maximalAtlas {q' : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) :
    ContDiffOn 𝕜 n (q.symm.trans q') (q.symm.trans q').source := fun _ hz ↦
  (contDiffAt_symm_trans_of_mem_maximalAtlas hq hq' hz).contDiffWithinAt

/-- The inverse of a transition map `q.symm.trans q'` between two charts of the maximal atlas is
`C^n` at every point of its target. -/
theorem contDiffAt_symm_trans_symm_of_mem_maximalAtlas {q' : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    {z : E} (hz : z ∈ (q.symm.trans q').target) : ContDiffAt 𝕜 n (q.symm.trans q').symm z :=
  contDiffAt_of_mem_contDiffGroupoid
    ((contDiffGroupoid n 𝓘(𝕜, E)).symm (IsManifold.compatible_of_mem_maximalAtlas hq hq')) hz

variable [IsManifold 𝓘(𝕜, E) n M]

/-- A chart `q` of the maximal atlas followed by a chart `e` of the model space which is `C^n` on
its source, with `C^n` inverse on its target, is again a chart of the maximal atlas. -/
theorem trans_mem_maximalAtlas_of_contDiffAt {e : OpenPartialHomeomorph E E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (he : ∀ z ∈ e.source, ContDiffAt 𝕜 n e z)
    (hes : ∀ z ∈ e.target, ContDiffAt 𝕜 n e.symm z) :
    q.trans e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M := by
  refine (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).2 ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hz
    rw [OpenPartialHomeomorph.coe_trans]
    exact ((contMDiffAt_iff_contDiffAt.2 (he _ hz.2)).comp z
      (contMDiffAt_of_mem_maximalAtlas hq hz.1)).contMDiffWithinAt
  · rw [OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage] at hz
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans]
    exact ((contMDiffAt_symm_of_mem_maximalAtlas hq hz.2).comp z
      (contMDiffAt_iff_contDiffAt.2 (hes _ hz.1))).contMDiffWithinAt

end MaximalAtlas

section FDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : WithTop ℕ∞}
  {q q' : OpenPartialHomeomorph M E}

/-- The transition map `q.symm.trans q'` between two charts of the `C^n` maximal atlas, `n ≠ 0`,
has an invertible derivative at each point of its source. -/
theorem exists_hasFDerivAt_symm_trans (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    {z : E} (hz : z ∈ (q.symm.trans q').source) :
    ∃ A : E ≃L[𝕜] E, HasFDerivAt (q.symm.trans q') (A : E →L[𝕜] E) z :=
  OpenPartialHomeomorph.exists_hasFDerivAt_of_chart _ hz
    ((contDiffAt_symm_trans_of_mem_maximalAtlas hq hq' hz).differentiableAt hn)
    ((contDiffAt_symm_trans_symm_of_mem_maximalAtlas hq hq'
      ((q.symm.trans q').map_source hz)).differentiableAt hn)

end FDeriv

section StrictFDeriv

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : WithTop ℕ∞}
  {q q' : OpenPartialHomeomorph M E}

end StrictFDeriv

section Preferred

/-- On the source of the preferred chart at `p`, `f` agrees with its coordinate expression
`f ∘ (chartAt E p).symm` read through the chart. -/
theorem eqOn_comp_chartAt_symm {E M α : Type*} [TopologicalSpace E] [TopologicalSpace M]
    [ChartedSpace E M] {f : M → α} (p : M) :
    EqOn f ((f ∘ (chartAt E p).symm) ∘ chartAt E p) (chartAt E p).source := fun y hy ↦ by
  simp [(chartAt E p).left_inv hy]

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → F}

/-- The coordinate expression of a `C^n` function is `C^n` on the chart target. -/
theorem contDiffOn_comp_chartAt_symm {n : WithTop ℕ∞} [IsManifold 𝓘(𝕜, E) n M]
    (hf : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, F) n f) (p : M) :
    ContDiffOn 𝕜 n (f ∘ (chartAt E p).symm) (chartAt E p).target :=
  (hf.comp_contMDiffOn contMDiffOn_chart_symm).contDiffOn

variable [IsManifold 𝓘(𝕜, E) 1 M]

end Preferred

section Dual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- **The transformation law of covectors under a change of chart.** The frequency in the chart
`e₂` of the covector `⟪η, ·⟫ ∘ de₁_x` is the image of `η` under the inverse adjoint of the
derivative of the transition `e₂ ∘ e₁⁻¹` at `e₁ x`. -/
theorem toDual_symm_comp_inverse_mvfderiv {e₁ e₂ : OpenPartialHomeomorph M E}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) (η : E) :
    (InnerProductSpace.toDual ℝ E).symm
        (((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, E) e₁ x)).comp (mvfderiv 𝓘(ℝ, E) e₂ x).inverse) =
      ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (e₁.symm.trans e₂) (e₁ x))) η := by
  have hxκ : e₁ x ∈ (e₁.symm.trans e₂).source := by
    simp [e₁.map_source hx₁, e₁.left_inv hx₁, hx₂]
  obtain ⟨A, hA⟩ := exists_hasFDerivAt_symm_trans one_ne_zero he₁ he₂ hxκ
  -- The chain rule: `de₂_x = A ∘ de₁_x`.
  have hD : ∀ w, A (mvfderiv 𝓘(ℝ, E) e₁ x w) = mvfderiv 𝓘(ℝ, E) e₂ x w := fun w ↦ by
    have h := OpenPartialHomeomorph.mvfderiv_eq_fderiv_symm_trans_comp hxκ
      (by rw [e₁.left_inv hx₁]; exact mdifferentiableAt_of_mem_maximalAtlas he₁ hx₁)
      hA.differentiableAt
    rw [e₁.left_inv hx₁, hA.fderiv] at h
    exact (DFunLike.congr_fun h w).symm
  rw [hA.fderiv, ContinuousLinearMap.ringInverse_eq_inverse, ContinuousLinearMap.inverse_equiv,
    LinearIsometryEquiv.symm_apply_eq]
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  congr 1
  refine A.injective ?_
  simpa using (hD _).trans ((isInvertible_mvfderiv_chart he₂ hx₂).self_apply_inverse v)

omit [ChartedSpace E M] in
/-- The inverse adjoint of the derivative of the transition `e ∘ e⁻¹` from a chart to itself is the
identity at every point of the chart target. -/
theorem adjoint_ringInverse_fderiv_comp_symm_eq_one {e : OpenPartialHomeomorph M E} {y : E}
    (hy : y ∈ e.target) :
    ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (e ∘ e.symm) y)) = 1 := by
  have hid : (e ∘ e.symm : E → E) =ᶠ[𝓝 y] id := e.eventually_right_inverse hy
  rw [hid.fderiv_eq, fderiv_id, ← ContinuousLinearMap.one_def, Ring.inverse_one,
    ContinuousLinearMap.adjoint_one]

omit [CompleteSpace E] in
/-- The covector `⟪η, ·⟫ ∘ de_x` read through a chart `e` at `x` vanishes exactly when `η = 0`,
since `de_x` is invertible. -/
theorem innerSL_comp_mvfderiv_eq_zero_iff {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : M} (hx : x ∈ e.source) {η : E} :
    (innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, E) e x) = 0 ↔ η = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h' := DFunLike.congr_fun h ((mvfderiv 𝓘(ℝ, E) e x).inverse η)
  simpa [(isInvertible_mvfderiv_chart he hx).self_apply_inverse] using h'

/-- A covector `ξ ∈ T*ₓM` is `⟪η, ·⟫ ∘ de_x` for the frequency `η` dual to `ξ ∘ (de_x)⁻¹`. -/
theorem innerSL_toDual_symm_comp_inverse_mvfderiv {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : M} (hx : x ∈ e.source)
    (ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    (innerSL ℝ ((InnerProductSpace.toDual ℝ E).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, E) e x).inverse))).comp (mvfderiv 𝓘(ℝ, E) e x) = ξ := by
  ext v
  simp [InnerProductSpace.toDual_symm_apply, (isInvertible_mvfderiv_chart he hx).inverse_apply_self]

/-- The frequency `η` dual to `ξ ∘ (de_x)⁻¹` of a nonzero covector `ξ ∈ T*ₓM` is nonzero. -/
theorem toDual_symm_comp_inverse_mvfderiv_ne_zero {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : M} (hx : x ∈ e.source)
    {ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    (InnerProductSpace.toDual ℝ E).symm (ξ.comp (mvfderiv 𝓘(ℝ, E) e x).inverse) ≠ 0 :=
  fun h0 ↦ hξ <| by
    rw [← innerSL_toDual_symm_comp_inverse_mvfderiv he hx ξ, h0]
    simp

end Dual

end TauCeti

namespace OpenPartialHomeomorph

section Adjoint

open InnerProductSpace
open scoped InnerProduct

variable {H H' M N : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {IV : ModelWithCorners ℝ V H} {IW : ModelWithCorners ℝ W H'}

/-- In an open partial homeomorphism `c` into a real Hilbert space, smooth on its source with
smooth inverse on its target, a covector `ξ` at `x ∈ c.source` is read as the zero vector of `V`
exactly when it is zero. -/
theorem toDual_symm_comp_mfderiv_symm_eq_zero_iff (c : OpenPartialHomeomorph M V)
    (hc : ContMDiffOn IV 𝓘(ℝ, V) ∞ c c.source) (hcs : ContMDiffOn 𝓘(ℝ, V) IV ∞ c.symm c.target)
    {x : M} (hx : x ∈ c.source) {ξ : TangentSpace IV x →L[ℝ] ℝ} :
    (toDual ℝ V).symm (ξ ∘L mfderiv 𝓘(ℝ, V) IV c.symm (c x)) = 0 ↔ ξ = 0 := by
  have hcx : MDifferentiableAt IV 𝓘(ℝ, V) c x :=
    (hc.mdifferentiableOn (by simp) x hx).mdifferentiableAt (c.open_source.mem_nhds hx)
  have hcsx : MDifferentiableAt 𝓘(ℝ, V) IV c.symm (c x) :=
    (hcs.mdifferentiableOn (by simp) _ (c.map_source hx)).mdifferentiableAt
      (c.open_target.mem_nhds (c.map_source hx))
  refine (toDual ℝ V).symm.map_eq_zero_iff.trans ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_,
    fun h ↦ by subst h; exact ContinuousLinearMap.zero_comp _⟩
  rw [← c.mfderiv_symm_apply_mfderiv_apply hx hcx hcsx v]
  exact congr($h (mfderiv IV 𝓘(ℝ, V) c x v))

end Adjoint

end OpenPartialHomeomorph
