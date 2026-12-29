/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DifferentialForm/Integration/ChangeOfVariables.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.ExtChartAt.Integral

/-!
# Change of variables for top-form integrals

Let `f : M → N` be an open embedding between manifolds modelled on finite-dimensional real
vector spaces `E` and `E'` of the same dimension, with invertible manifold derivative at every
point. Pulling back a top form supported in the range of `f` preserves integrability, and if `f`
preserves the given orientations then it preserves the integral:
$$\int_M f^*\varphi = \int_N \varphi.$$
An orientation-reversing `f` changes the sign of the integral, and homeomorphisms are the case
`range f = univ`. The two model spaces need not coincide: for example `M` may be a surface
modelled on `ℂ` or `EuclideanSpace ℝ (Fin 2)` and `N` a torus modelled on `ℝ × ℝ`. Manifolds with
boundary and corners are allowed: derivatives in charts are taken within the model range.

The same holds locally. Let `e` be an open partial homeomorphism agreeing with a differentiable
map `f` on its source, and let `φ` be an integrable top form supported in the target of `e`. A
form `ψ` supported in the source that agrees there with `f^*φ` has integral `∫_N φ`
when `f` preserves orientation on the source, and `-∫_N φ` when it reverses it. This is how the
pullback along a map that is only locally a diffeomorphism, such as the sheets of a covering or of
a map over a regular value, is integrated piece by piece.

The proof is chartwise, after fixing a continuous linear equivalence `C : E ≃ E'`, which carries
a basis `b` and its Haar measure on `E` to the basis `C ∘ b` and its Haar measure on `E'`. On a
Borel piece `s` of the overlap of a chart at `β` of `M` with the preimage of a chart at `α` of
`N`, the coefficient of `f^*φ` in the chart at `β` is the determinant of `C⁻¹ ∘ T`, for the
coordinate expression `T` of `f`, times the coefficient of `φ` in the chart at `α`
(`TauCeti.RoughForm.inChartAt_mpullback_apply_basis_eq_det_mul`). The chart signs of orientation
lifts whose model orientations correspond under `C` compensate the sign of that determinant
(`TauCeti.Manifold.OrientationLift.signAt_mul_signAt_mul_det_pos`). The Jacobian change of
variables for the endomorphism `C⁻¹ ∘ T` of `E` then identifies the integrals over the two
coordinate images of the piece. A finite cover of the support of `φ` by chart pieces in `N`,
together with the corresponding pieces of `M`, assembles these pieces into the integrals over `N`
and `M`.

## Main results

* `TauCeti.RoughForm.setLIntegral_ofReal_abs_inChartAt_mpullback`: on a chart piece, the lower
  integral of the absolute coefficient of `f^*φ` is that of `φ` over the image piece.
* `OpenPartialHomeomorph.integrableTopForm_of_eq_mpullback`: such a form is integrable when `φ`
  is and the model spaces have the same dimension.
* `OpenPartialHomeomorph.integralTopForm_of_eq_mpullback_of_isOrientationPreservingAt`,
  `OpenPartialHomeomorph.integralTopForm_of_eq_mpullback_of_isOrientationReversingAt`: change of
  variables along `e`.
* `Topology.IsOpenEmbedding.integrableTopForm_mpullback_iff`: pullback along an open embedding
  with invertible derivative preserves and reflects integrability of top forms supported in its
  range.
* `Topology.IsOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt`: an
  orientation-preserving such embedding preserves the integral of top forms supported in its
  range, and `Topology.IsOpenEmbedding.integralTopForm_mpullback_of_isOrientationReversingAt`:
  an orientation-reversing one negates it.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Proposition 16.6.

The Jacobian step uses `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul` and
`MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul`.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped Manifold

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J 1 N] {k : ℕ}

namespace TauCeti

section ChartPiece

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [BorelSpace E] [MeasurableSpace E']
  [BorelSpace E'] in
/-- The Jacobian data of the coordinate expression of `f`, read in `E` through `C : E ≃ E'`, on
the chart image of a Borel piece of a chart overlap: the image is measurable, the coordinate
expression is injective on it and has the within-range derivative followed by `C⁻¹` there, and it
carries the piece onto the preimage under `C` of the chart image of `f '' s`. -/
private theorem coordinate_jacobian_data (C : E ≃L[ℝ] E') {f : M → N} {s : Set M}
    (hinj : InjOn f s) (hf : ∀ x ∈ s, MDifferentiableAt I J f x) {β : M} {α : N}
    (hs : IsChartMeasurable I s)
    (hsub : s ⊆ (extChartAt I β).source ∩ f ⁻¹' (extChartAt J α).source) :
    MeasurableSet ((extChartAt I β) '' s) ∧
    (C.symm ∘ extChartAt J α ∘ f ∘ (extChartAt I β).symm) '' ((extChartAt I β) '' s) =
      C ⁻¹' ((extChartAt J α) '' (f '' s)) ∧
    InjOn (C.symm ∘ extChartAt J α ∘ f ∘ (extChartAt I β).symm) ((extChartAt I β) '' s) ∧
    ∀ z ∈ (extChartAt I β) '' s, HasFDerivWithinAt
      (C.symm ∘ extChartAt J α ∘ f ∘ (extChartAt I β).symm)
      ((C.symm : E' →L[ℝ] E) ∘L
        fderivWithin ℝ (extChartAt J α ∘ f ∘ (extChartAt I β).symm) (range I) z)
      ((extChartAt I β) '' s) z := by
  refine ⟨hs.image_extChartAt β fun x hx ↦ (hsub hx).1, ?_, ?_, ?_⟩
  · rw [← C.image_symm_eq_preimage, image_comp]
    congr 1
    rw [image_image, image_image]
    exact image_congr fun x hx ↦ by
      simp only [Function.comp_apply, (extChartAt I β).left_inv (hsub hx).1]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    simp only [Function.comp_apply, (extChartAt I β).left_inv (hsub hx).1,
      (extChartAt I β).left_inv (hsub hy).1, C.symm.injective.eq_iff] at h
    rw [hinj hx hy ((extChartAt J α).injOn (hsub hx).2 (hsub hy).2 h)]
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ (chartAt H β).source := by simpa only [extChartAt_source] using (hsub hx).1
    have hfx' : f x ∈ (chartAt H' α).source := by
      simpa only [extChartAt_source, mem_preimage] using (hsub hx).2
    exact (C.symm : E' →L[ℝ] E).hasFDerivAt.comp_hasFDerivWithinAt _
      (((mdifferentiableAt_iff_of_mem_source hx' hfx').mp (hf x hx)).2.hasFDerivWithinAt.mono
        (image_subset_iff.mpr fun y hy ↦
          extChartAt_target_subset_range β ((extChartAt I β).map_source (hsub hy).1)))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace E'] [BorelSpace E'] in
/-- On a Borel piece `s` of a chart overlap, the coefficient of `f^*φ` in the chart at `β` is the
determinant of the coordinate expression of `f`, read in `E` through `C`, times the coefficient
of `φ` in the chart at `α` and the basis `C ∘ b`, evaluated along the coordinate expression. -/
private theorem RoughForm.signedInChartAt_mpullback_eq_det_mul (φ : RoughForm J N ℝ k)
    (b : Module.Basis (Fin k) ℝ E) (C : E ≃L[ℝ] E') {f : M → N} {s : Set M}
    (hf : ∀ x ∈ s, MDifferentiableAt I J f x) {β : M} {α : N}
    (hsub : s ⊆ (extChartAt I β).source ∩ f ⁻¹' (extChartAt J α).source)
    (σ : M → ℤˣ) (σ' : N → ℤˣ) {x : M} (hx : x ∈ s) :
    (mpullback I J f φ).signedInChartAt b β (fun y ↦ σ y) (extChartAt I β x) =
      (σ x : ℝ) * (σ' (f x) : ℝ) *
        ((C.symm : E' →L[ℝ] E) ∘L fderivWithin ℝ (extChartAt J α ∘ f ∘ (extChartAt I β).symm)
          (range I) (extChartAt I β x)).det *
        φ.signedInChartAt (b.map C.toLinearEquiv) α (fun y ↦ σ' y)
          (C ((C.symm ∘ extChartAt J α ∘ f ∘ (extChartAt I β).symm) (extChartAt I β x))) := by
  have hσ : ((σ' (f x) : ℤ) : ℝ) * (σ' (f x) : ℤ) = 1 := by
    exact_mod_cast Int.isUnit_mul_self (σ' (f x)).isUnit
  rw [signedInChartAt_apply_of_mem_source _ _ _ _ (hsub hx).1, Function.comp_apply,
    C.apply_symm_apply, Function.comp_apply, Function.comp_apply,
    (extChartAt I β).left_inv (hsub hx).1,
    signedInChartAt_apply_of_mem_source _ _ _ _ (hsub hx).2,
    φ.inChartAt_mpullback_apply_basis_eq_det_mul b C (hsub hx).1 (hsub hx).2 (hf x hx)]
  linear_combination
    (-((σ x : ℤ) : ℝ) * ((C.symm : E' →L[ℝ] E) ∘L fderivWithin ℝ
      (extChartAt J α ∘ f ∘ (extChartAt I β).symm) (range I) (extChartAt I β x)).det *
        φ.inChartAt α (extChartAt J α (f x)) (b.map C.toLinearEquiv)) * hσ

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- On a Borel piece `s` of a chart overlap on which `f` is injective and differentiable, the
unsigned coefficient of `f^*φ` is integrable on the chart image of `s` exactly when the unsigned
coefficient of `φ` is integrable on the chart image of `f '' s`. The two model spaces are compared
through `C : E ≃ E'`, which carries the basis `b` and the Haar measure `μ` of `E` to those used on
`E'`. No orientation is involved. -/
theorem RoughForm.integrableOn_signedInChartAt_one_mpullback_iff (φ : RoughForm J N ℝ k)
    (b : Module.Basis (Fin k) ℝ E) (C : E ≃L[ℝ] E') {f : M → N} {s : Set M} (hinj : InjOn f s)
    (hf : ∀ x ∈ s, MDifferentiableAt I J f x) {β : M} {α : N} (hs : IsChartMeasurable I s)
    (hsub : s ⊆ (extChartAt I β).source ∩ f ⁻¹' (extChartAt J α).source)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    IntegrableOn ((mpullback I J f φ).signedInChartAt b β (fun _ ↦ 1))
        ((extChartAt I β) '' s) μ ↔
      IntegrableOn (φ.signedInChartAt (b.map C.toLinearEquiv) α (fun _ ↦ 1))
        ((extChartAt J α) '' (f '' s)) (μ.map C) := by
  have := b.finiteDimensional_of_finite
  obtain ⟨hm, himage, hinjT, hD⟩ := coordinate_jacobian_data C hinj hf hs hsub
  have hC : MeasurableEmbedding C := C.toHomeomorph.measurableEmbedding
  rw [hC.integrableOn_map_iff, ← himage,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hm hD hinjT]
  have hd : AEStronglyMeasurable (fun z ↦ ((C.symm : E' →L[ℝ] E) ∘L fderivWithin ℝ
      (extChartAt J α ∘ f ∘ (extChartAt I β).symm) (range I) z).toLinearMap.det)
      (μ.restrict ((extChartAt I β) '' s)) :=
    (ContinuousLinearMap.continuous_det.measurable.comp_aemeasurable
      (aemeasurable_fderivWithin μ hm hD)).aestronglyMeasurable
  have hc : ∀ z ∈ (extChartAt I β) '' s,
      (mpullback I J f φ).signedInChartAt b β (fun _ ↦ 1) z =
        ((C.symm : E' →L[ℝ] E) ∘L fderivWithin ℝ (extChartAt J α ∘ f ∘ (extChartAt I β).symm)
          (range I) z).toLinearMap.det *
          (φ.signedInChartAt (b.map C.toLinearEquiv) α (fun _ ↦ 1) ∘ C)
            ((C.symm ∘ extChartAt J α ∘ f ∘ (extChartAt I β).symm) z) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [RoughForm.signedInChartAt_mpullback_eq_det_mul φ b C hf hsub (fun _ ↦ 1) (fun _ ↦ 1) hx]
    simp only [Units.val_one, Int.cast_one, one_mul, Function.comp_apply, ContinuousLinearMap.det]
  rw [integrableOn_congr_fun hc hm]
  simpa only [IntegrableOn, smul_eq_mul] using
    MeasureTheory.integrable_smul_iff_abs_smul (F := ℝ) hd

/-- On a Borel piece `s` of a chart overlap on which `f` is injective and orientation
preserving, the signed chart integral of `f^*φ` over the chart image of `s` equals the signed
chart integral of `φ` over the chart image of `f '' s`, for orientation lifts whose model
orientations correspond under `C : E ≃ E'`. The integral on `E'` uses the basis `C ∘ b` and the
image under `C` of the Haar measure `μ` of `E`. -/
theorem RoughForm.integral_signedInChartAt_mpullback_eq (φ : RoughForm J N ℝ k)
    (b : Module.Basis (Fin k) ℝ E) (C : E ≃L[ℝ] E') (l : Manifold.OrientationLift I M (Fin k))
    (l' : Manifold.OrientationLift J N (Fin k))
    (hl : l'.modelOrientation = Orientation.map (Fin k) C.toLinearEquiv l.modelOrientation)
    {f : M → N} {s : Set M} (hinj : InjOn f s)
    (ho : ∀ x ∈ s, Manifold.Orientation.IsOrientationPreservingAt (Manifold.Orientation.mk l)
      (Manifold.Orientation.mk l') f x)
    {β : M} {α : N} (hs : IsChartMeasurable I s)
    (hsub : s ⊆ (extChartAt I β).source ∩ f ⁻¹' (extChartAt J α).source)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∫ z in (extChartAt I β) '' s,
        (mpullback I J f φ).signedInChartAt b β (fun x ↦ l.signAt β x) z ∂μ =
      ∫ w in (extChartAt J α) '' (f '' s),
        φ.signedInChartAt (b.map C.toLinearEquiv) α (fun y ↦ l'.signAt α y) w ∂(μ.map C) := by
  have hf (x : M) (hx : x ∈ s) :=
    mdifferentiableAt_of_isInvertible_mfderiv (ho x hx).isInvertible_mfderiv
  obtain ⟨hm, himage, hinjT, hD⟩ := coordinate_jacobian_data C hinj hf hs hsub
  have hC : MeasurableEmbedding C := C.toHomeomorph.measurableEmbedding
  rw [hC.setIntegral_map, ← himage,
    integral_image_eq_integral_abs_det_fderiv_smul μ hm hD hinjT]
  refine setIntegral_congr_fun hm ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ (chartAt H β).source := by simpa only [extChartAt_source] using (hsub hx).1
  have hfx' : f x ∈ (chartAt H' α).source := by
    simpa only [extChartAt_source, mem_preimage] using (hsub hx).2
  have hpos := l.signAt_mul_signAt_mul_det_pos l' C hl (ho x hx) hx' hfx'
  beta_reduce
  rw [RoughForm.signedInChartAt_mpullback_eq_det_mul φ b C hf hsub (l.signAt β) (l'.signAt α) hx,
    smul_eq_mul]
  -- The chart signs are `±1`, and `hpos` fixes the sign of the Jacobian against them.
  generalize ((C.symm : E' →L[ℝ] E) ∘L fderivWithin ℝ (extChartAt J α ∘ f ∘ (extChartAt I β).symm)
    (range I) (extChartAt I β x)).det = d at hpos ⊢
  have hu (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  have habs : |d| = (l.signAt β x : ℤ) * (l'.signAt α (f x) : ℤ) * d := by
    rw [← abs_of_pos hpos, abs_mul, abs_mul, hu, hu, one_mul, one_mul]
  rw [habs]

end ChartPiece

end TauCeti

namespace OpenPartialHomeomorph

open TauCeti

variable (e : OpenPartialHomeomorph M N) {f : M → N}

end OpenPartialHomeomorph

namespace Topology.IsOpenEmbedding

open TauCeti

/-- Pullback along an open embedding whose manifold derivative is invertible at every point, between
manifolds modelled on spaces of the same dimension, preserves and reflects integrability of top
forms supported in its range. -/
theorem integrableTopForm_mpullback_iff {f : M → N} (hf : IsOpenEmbedding f)
    (hd : ∀ x, (mfderiv I J f x).IsInvertible) (hE : Module.finrank ℝ E = Module.finrank ℝ E')
    {φ : RoughForm J N ℝ k} (hφ : _root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] ℝ) φ ⊆ range f) :
    IntegrableTopForm (mpullback I J f φ) ↔ IntegrableTopForm φ := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace E' := borel E'
  have : BorelSpace E' := ⟨rfl⟩
  let C := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) hE
  have hts := φ.tsupport_mpullback_eq_preimage hf.continuous hf.isOpenMap hd
  -- Over each point `p` of `M`, the overlap of the chart at `p` with the preimage of the chart
  -- at `f p` is a chart piece on which the two coefficients have the same integrability.
  let u : M → Set M := fun p ↦ (chartAt H p).source ∩ f ⁻¹' (chartAt H' (f p)).source
  have hu (p : M) : IsOpen (u p) :=
    (chartAt H p).open_source.inter ((chartAt H' (f p)).open_source.preimage hf.continuous)
  have hsub (p : M) : u p ⊆ (extChartAt I p).source ∩ f ⁻¹' (extChartAt J (f p)).source := by
    simp only [u, extChartAt_source, Subset.rfl]
  have hpiece (b : Module.Basis (Fin k) ℝ E) (p : M) := by
    have h := φ.integrableOn_signedInChartAt_one_mpullback_iff b C hf.injective.injOn
      (fun x _ ↦ mdifferentiableAt_of_isInvertible_mfderiv (hd x)) (hu p).isChartMeasurable
      (hsub p) b.addHaar
    rwa [Module.Basis.map_addHaar] at h
  constructor
  · intro h
    obtain ⟨hc, ⟨b⟩, hi⟩ := (integrableTopForm_iff _).mp h
    rw [hts] at hc
    refine φ.integrableTopForm_of_open_cover ?_ (b.map C.toLinearEquiv) (fun p ↦ f p)
      (fun p ↦ f '' u p) (fun p ↦ hf.isOpenMap _ (hu p))
      (fun p ↦ image_subset_iff.mpr inter_subset_right) ?_
      fun p ↦ (hpiece b p).mp (hi b p).integrableOn
    · simpa only [image_preimage_eq_of_subset hφ] using hc.image hf.continuous
    · intro y hy
      obtain ⟨x, rfl⟩ := hφ hy
      exact mem_iUnion.mpr ⟨x, mem_image_of_mem f ⟨mem_chart_source H x, mem_chart_source H' (f x)⟩⟩
  · intro h
    obtain ⟨hc, ⟨b'⟩, hi⟩ := (integrableTopForm_iff _).mp h
    let b := b'.map C.symm.toLinearEquiv
    refine (mpullback I J f φ).integrableTopForm_of_open_cover ?_ b id u hu
      (fun p ↦ inter_subset_left) (fun x _ ↦ mem_iUnion.mpr
        ⟨x, mem_chart_source H x, mem_chart_source H' (f x)⟩)
      fun p ↦ (hpiece b p).mpr (hi _ (f p)).integrableOn
    rw [hts]
    exact hf.isInducing.isCompact_preimage' hc hφ

/-- **Change of variables for top forms along an open embedding.** Pullback along an
orientation-preserving open embedding preserves the integral of every top form supported in its
range: `∫_M f^*φ = ∫_N φ`. The two manifolds may be modelled on different spaces. Both sides
vanish together when `φ` is not integrable. -/
theorem integralTopForm_mpullback_of_isOrientationPreservingAt {f : M → N}
    (hf : IsOpenEmbedding f) {o : Manifold.Orientation I M (Fin k)}
    {o' : Manifold.Orientation J N (Fin k)}
    (ho : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o' f x) {φ : RoughForm J N ℝ k}
    (hφ : _root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] ℝ) φ ⊆ range f) :
    integralTopForm o (mpullback I J f φ) = integralTopForm o' φ := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace E' := borel E'
  have : BorelSpace E' := ⟨rfl⟩
  have hd (x : M) := (ho x).isInvertible_mfderiv
  have hE : Module.finrank ℝ E = Module.finrank ℝ E' := o.card_eq.symm.trans o'.card_eq
  have hint := hf.integrableTopForm_mpullback_iff hd hE hφ
  by_cases hφi : IntegrableTopForm φ
  swap
  · rw [integralTopForm_eq_zero_of_not_integrable _ _ hφi,
      integralTopForm_eq_zero_of_not_integrable _ _ (mt hint.mp hφi)]
  -- Represent both orientations by lifts whose model orientations correspond under a fixed
  -- equivalence `C` of the model spaces.
  let C := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) hE
  obtain ⟨l, rfl⟩ := o.exists_lift
  obtain ⟨l', rfl, hl⟩ :=
    o'.exists_lift_modelOrientation_eq (Orientation.map (Fin k) C.toLinearEquiv l.modelOrientation)
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using l.card_eq.symm)
  -- A finite cover of the support of `φ` by images of overlaps of charts of `M` with preimages
  -- of charts of `N`; its preimage under `f` covers the support of the pullback.
  let v : M → Set N := fun p ↦ f '' ((chartAt H p).source ∩ f ⁻¹' (chartAt H' (f p)).source)
  have hv (p : M) : IsOpen (v p) := hf.isOpenMap _
    ((chartAt H p).open_source.inter ((chartAt H' (f p)).open_source.preimage hf.continuous))
  obtain ⟨t, ht⟩ := hφi.isCompact.elim_finite_subcover v hv fun y hy ↦ by
    obtain ⟨x, rfl⟩ := hφ hy
    exact mem_iUnion.mpr ⟨x, mem_image_of_mem f ⟨mem_chart_source H x, mem_chart_source H' (f x)⟩⟩
  let α : Fin t.card → M := fun i ↦ t.equivFin.symm i
  let w : Fin t.card → Set N := fun i ↦ v (α i)
  have hcover : _root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] ℝ) φ ⊆ ⋃ i, w i := by
    intro y hy
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.mp (ht hy)
    exact mem_iUnion.mpr ⟨t.equivFin ⟨q, hq⟩, by simpa only [w, α, Equiv.symm_apply_apply]⟩
  have hw (i : Fin t.card) : w i ⊆ (extChartAt J (f (α i))).source := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [extChartAt_source, mem_preimage] using hx.2
  have hu (i : Fin t.card) : f ⁻¹' w i ⊆ (extChartAt I (α i)).source := fun x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := hx
    rw [← hf.injective hyx]
    simpa only [extChartAt_source] using hy.1
  rw [integralTopForm_eq_sum_disjointed_chart_integrals l _ (hint.mpr hφi) b α
      (fun i ↦ f ⁻¹' w i) (fun i ↦ (hv _).preimage hf.continuous) hu
      ((RoughForm.tsupport_mpullback_subset_preimage hf.continuous φ).trans
        (by simpa only [preimage_iUnion] using preimage_mono hcover)),
    integralTopForm_eq_sum_disjointed_chart_integrals l' φ hφi (b.map C.toLinearEquiv)
      (fun i ↦ f (α i)) w (fun i ↦ hv _) hw hcover, hl, Orientation.signBasis_map]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hdisj : disjointed (fun j ↦ f ⁻¹' w j) i = f ⁻¹' disjointed w i := by
    simp only [disjointed_eq_inter_compl, preimage_inter, preimage_iInter, preimage_compl]
  have hs : IsChartMeasurable I (f ⁻¹' disjointed w i) := by
    rw [← hdisj]
    exact IsChartMeasurable.disjointed (fun j ↦ ((hv _).preimage hf.continuous).isChartMeasurable) i
  have h := φ.integral_signedInChartAt_mpullback_eq b C l l' hl hf.injective.injOn
    (fun x _ ↦ ho x) hs
    (fun x hx ↦ ⟨hu i (preimage_mono (disjointed_subset w i) hx),
      hw i (disjointed_subset w i hx)⟩) b.addHaar
  rwa [image_preimage_eq_of_subset ((disjointed_subset w i).trans
    (image_subset_range _ _)), ← hdisj, Module.Basis.map_addHaar] at h

end Topology.IsOpenEmbedding
