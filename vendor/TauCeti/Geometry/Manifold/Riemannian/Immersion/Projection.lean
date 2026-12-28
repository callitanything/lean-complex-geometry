/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Riemannian/Immersion/Projection.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.RankOne
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Tangent and normal projections along immersions

For an immersion `f : M → N`, the tangent space of the immersed source at `x`
is the range of `mfderiv I J f x` in `TangentSpace J (f x)`. Its orthogonal complement is
its normal space. Both orthogonal projections preserve the regularity of tangent fields
along `f`. In particular, projecting an ambient covariant derivative to its normal part
is a regular operation, as required in the construction of the second fundamental form
and the normal connection.

The projections use the native range, orthogonal complement and `Submodule.starProjection`.
They are taken separately over each source point, so the results apply to immersions with
self-intersections, not only to embeddings. The proof orthogonalizes the image of a local
source frame. No source metric is required. The statements allow models with corners and
finite differentiability: `C^(n+1)` regularity of the map and `C^n` regularity of the ambient
metric suffice, with only `C^1` manifold structure on the source and target.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 8
  (tangential and normal projections in the Gauss formula).
-/

public section

open Bundle Manifold Filter
open scoped ContDiff Manifold Topology

noncomputable section

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsManifold J 1 N]
  {m n : ℕ∞ω} [IsManifold I 1 M]
  [IsContMDiffRiemannianBundle J n F (fun y : N ↦ TangentSpace J y)]
  {f : M → N} {W : (x : M) → TangentSpace J (f x)} {x : M} {u : Set M}

/-- Tangential projections form a `C^n` endomorphism field at a point where the differential
is injective. Only the ambient manifold needs a metric; its model need not be finite-dimensional. -/
theorem ContMDiffAt.starProjection_range_mfderiv
    (hf : ContMDiffAt I J m f x) (hnm : n + 1 ≤ m)
    (hinj : Function.Injective (mfderiv I J f x)) :
    ContMDiffAt I (J.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
        (E := fun z ↦ TangentSpace J z →L[ℝ] TangentSpace J z)
        (f y) (mfderiv I J f y).range.starProjection) x := by
  classical
  -- A frame centered at x has constant coordinates there; smooth transitions are not needed.
  -- Push it forward, apply Gram–Schmidt, then sum the projections onto its lines.
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  let v (i : Fin (Module.finrank ℝ E)) (y : M) :=
    mfderiv I J f y (e.localFrame b i y)
  have hv (i) : ContMDiffAt I (J.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F (f y) (v i y)) x := by
    have hs : ContMDiffAt I (I.prod 𝓘(ℝ, E)) n
        (fun y ↦ TotalSpace.mk' E y (e.localFrame b i y)) x := by
      rw [contMDiffAt_section_iff]
      refine (contMDiffAt_const (c := b i)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
      -- Fold trivializationAt back to e so the trivialization lemmas match the coordinates.
      change (e ⟨y, e.localFrame b i y⟩).2 = b i
      rw [e.localFrame_apply_of_mem_baseSet b hy, Trivialization.basisAt,
        Module.Basis.map_apply, e.linearEquivAt_symm_apply, e.apply_mk_symm hy]
    exact hf.mfderiv_apply_sectionAlong hs hnm
  have hli : LinearIndependent ℝ (fun i ↦ v i x) := by
    have hx : x ∈ e.baseSet :=
      FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
    have hframe : LinearIndependent ℝ (fun i ↦ e.localFrame b i x) := by
      simpa only [e.localFrame_apply_of_mem_baseSet b hx] using
        (e.basisAt b hx).linearIndependent
    exact hframe.map' _ (LinearMap.ker_eq_bot.mpr hinj)
  let g (i : Fin (Module.finrank ℝ E)) (y : M) :=
    InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ v i y) i
  -- Pin the metric structure through its regularity witness: TangentSpace is reducible
  -- to the model, but its metric norm need not be the model norm.
  have hmetric : IsContMDiffRiemannianBundle J n F (fun y : N ↦ TangentSpace J y) :=
    inferInstance
  have hg (i) : ContMDiffAt I (J.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F (f y) (g i y)) x :=
    ContMDiffAt.gramSchmidtNormed_bundle (hmetric := hmetric) (b := f) (v := v) i
      (fun j _ ↦ hv j) (hli.linearIndepOn _)
  -- Pin the target norm too, so reducibility of TangentSpace does not select the model norm.
  have hs := ContMDiffAt.sum_sectionAlong Finset.univ _
    (hf.of_le (le_self_add.trans hnm))
    (fun i _ ↦ (hg i).rankOne_bundle (hmetric := hmetric)
      (W := TangentSpace J)
      (targetNorm := inferInstanceAs (∀ y : N, NormedAddCommGroup (TangentSpace J y))) (hg i))
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
  apply congrArg (TotalSpace.mk' (F →L[ℝ] F) (f y))
  have hspan : Submodule.span ℝ (Set.range (fun i ↦ v i y)) =
      (mfderiv I J f y).range :=
    e.span_range_localFrame_map b (mfderiv I J f y).toLinearMap hy
  rw [InnerProductSpace.starProjection_eq_sum_rankOne_gramSchmidtNormed (fun i ↦ v i y) hspan]

/-- Normal projections form a `C^n` endomorphism field at a point where the differential
is injective, without choosing a local normal frame or a finite-dimensional ambient model. -/
theorem ContMDiffAt.starProjection_orthogonal_range_mfderiv
    (hf : ContMDiffAt I J m f x) (hnm : n + 1 ≤ m)
    (hinj : Function.Injective (mfderiv I J f x)) :
    ContMDiffAt I (J.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
        (E := fun z ↦ TangentSpace J z →L[ℝ] TangentSpace J z)
        (f y) (mfderiv I J f y).rangeᗮ.starProjection) x := by
  have hid := TauCeti.contMDiff_id_endomorphism
    (I := J) (M := N) (F₁ := F) (V := TangentSpace J) (n := n)
  refine (((hid (f x)).comp x (hf.of_le (le_self_add.trans hnm))).sub_sectionAlong
    (hf.starProjection_range_mfderiv hnm hinj)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_)
  simp [Submodule.starProjection_orthogonal]
