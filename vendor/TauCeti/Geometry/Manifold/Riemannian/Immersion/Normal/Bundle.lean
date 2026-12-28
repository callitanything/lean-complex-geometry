/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Riemannian/Immersion/Normal/Bundle.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Projection
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.LinearAlgebra.Complex.Realification
public import TauCeti.LinearAlgebra.Dimension.Submodule
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import TauCeti.Topology.VectorBundle.RestrictScalars
public import TauCeti.Topology.VectorBundle.Subbundle

/-!
# The orthogonal normal bundle of an immersion

Let `f : M → N` be an immersion into a manifold whose tangent spaces carry a Riemannian metric.
Its normal space at `x : M` is the orthogonal complement of the range of `mfderiv I J f x` in
`T_{f x} N` (`TauCeti.orthogonalNormalSpace`). These spaces are indexed by the source point, so
two sheets of an immersion through one image point keep separate normal spaces. This file makes
them a smooth vector bundle `ν_f`, a subbundle of the pulled-back tangent bundle `f *ᵖ TN`,
together with the smooth orthogonal projection of `f *ᵖ TN` onto `ν_f`. This is the bundle in which
the second fundamental form and the normal connection of an immersion take values.

The normal spaces are closed (`TauCeti.isClosed_orthogonalNormalSpace`). When the range of the
differential admits an orthogonal projection, for instance for a finite-dimensional source, so do
the normal spaces, and their orthogonal complements are the tangent ranges
(`TauCeti.orthogonal_orthogonalNormalSpace`). The normal space is then isometric to the quotient
`T_{f x} N ⧸ range df_x` by `w ↦ [w]` (`TauCeti.orthogonalNormalSpaceEquivQuotient`, the inverse of
Mathlib's `Submodule.quotientEquivOrthogonal`). For a finite-dimensional source, the orthogonal
projection onto the normal space is `v ↦ v - df ((df* df)⁻¹ (df* v))`, where `df* df` is the
pullback metric on `T_x M` (`TauCeti.starProjection_orthogonalNormalSpace_eq_sub_mfderiv_inverse`).
It is a `C^m` self-map of `f *ᵖ TN` near every point where `f` is `C^n` with injective
differential, for `m + 1 ≤ n` and a `C^m` metric
(`TauCeti.contMDiffAt_starProjection_orthogonalNormalSpace`,
`TauCeti.contMDiff_starProjection_orthogonalNormalSpace`). The smoothness is that of the projection
onto `(range df)ᗮ`, `ContMDiffAt.starProjection_orthogonal_range_mfderiv` in
`TauCeti.Geometry.Manifold.Riemannian.Immersion.Projection`.

For a `C^n` immersion with `m + 1 ≤ n` into a finite-dimensional manifold, the normal spaces have
`C^m` local frames (`TauCeti.hasLocalContMDiffSubbundleFrames_orthogonalNormalSpace`), the ranges
of the normal projection, a `C^m` constant-rank fibrewise map, by the criterion
`TauCeti.hasLocalContMDiffSubbundleFrames_of_contMDiff_totalSpace_range`. With the
subspace topology of `f *ᵖ TN` they form a `C^m` vector bundle `ν_f` of rank `dim N - dim M`
(`TauCeti.orthogonalNormalFiberBundle`, `TauCeti.orthogonalNormalVectorBundle`,
`TauCeti.orthogonalNormalContMDiffVectorBundle`). The fibre bundle structure is a definition,
not a global instance, since it depends on the regularity hypotheses: install it with `letI`, as
the statements below do. Its atlas consists of the `C^m` local frames, so it depends on `m`, but
not on `n` or on the proofs of the hypotheses (`TauCeti.orthogonalNormalFiberBundle_congr`). The
inclusions of `ν_f` into `f *ᵖ TN` and `TN` are `C^m`
(`TauCeti.contMDiff_orthogonalNormalSpace_inclusion`,
`TauCeti.contMDiff_orthogonalNormalSpace_inclusion_tangentBundle`). For `k ≤ m`, a map into `ν_f`
is `C^k` (within a set) exactly when it is `C^k` into `f *ᵖ TN`
(`TauCeti.contMDiffWithinAt_orthogonalNormalSpace_mk_iff`), or when its base point is `C^k` and it
is `C^k` into `TN` (`TauCeti.contMDiffWithinAt_orthogonalNormalSpace_mk_iff_tangentBundle`). The
orthogonal projection of `f *ᵖ TN` onto `ν_f` is `C^m`
(`TauCeti.contMDiff_orthogonalProjectionOnto_orthogonalNormalSpace`). For a continuous metric, the
fibre norm of `ν_f` is continuous on its total space
(`TauCeti.continuous_norm_orthogonalNormalSpace`, an instance of `TauCeti.continuous_norm_subbundle`
for any family of subspaces of the fibres). No compactness, injectivity
of `f`, boundarylessness or choice of normal frame is assumed. The identity map has zero normal
spaces and a constant map has the whole ambient tangent space as normal space
(`TauCeti.orthogonalNormalSpace_id`, `TauCeti.orthogonalNormalSpace_const`). Precomposition with a
map whose differential is surjective does not change the normal space
(`TauCeti.orthogonalNormalSpace_comp`).

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 8, the normal bundle
  of an immersed submanifold.
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Lemma 10.32.
-/

public section

noncomputable section

open Bundle Manifold Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E V H G M N K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [FunLike K M N] [ContinuousMapClass K M N]

variable (I J) in
/-- The normal space of a map `f : M → N` at `x : M`: the orthogonal complement of the range of
the differential `mfderiv I J f x` in `T_{f x} N`. For an immersion these are the fibres of its
normal bundle `ν_f`. -/
def orthogonalNormalSpace (f : M → N) (x : M) : Submodule ℝ (TangentSpace J (f x)) :=
  (LinearMap.range (mfderiv I J f x).toLinearMap)ᗮ

/-- The normal space is the orthogonal complement of the range of the differential. -/
theorem orthogonalNormalSpace_def (f : M → N) (x : M) :
    orthogonalNormalSpace I J f x = (LinearMap.range (mfderiv I J f x).toLinearMap)ᗮ :=
  (rfl)

section OrthogonalProjection

variable {f : M → N} {x : M}
  [(LinearMap.range (mfderiv I J f x).toLinearMap).HasOrthogonalProjection]

/-- If the range of the differential admits an orthogonal projection, so does the normal space.
This applies in particular to a finite-dimensional source, where the range is finite-dimensional
and hence complete. -/
instance instHasOrthogonalProjectionOrthogonalNormalSpace :
    (orthogonalNormalSpace I J f x).HasOrthogonalProjection :=
  inferInstanceAs (LinearMap.range (mfderiv I J f x).toLinearMap)ᗮ.HasOrthogonalProjection

/-- The orthogonal projection onto the normal space is the orthogonal projection onto the
orthogonal complement of the range of the differential. Both sides are the same map:
`orthogonalNormalSpace I J f x` is this orthogonal complement by definition
(`TauCeti.orthogonalNormalSpace_def`), and `Submodule.HasOrthogonalProjection` is a `Prop`. -/
theorem starProjection_orthogonalNormalSpace :
    (orthogonalNormalSpace I J f x).starProjection =
      (LinearMap.range (mfderiv I J f x).toLinearMap)ᗮ.starProjection :=
  (rfl)

end OrthogonalProjection

section QuotientComparison

variable (f : M → N) (x : M)
  [(LinearMap.range (mfderiv I J f x).toLinearMap).HasOrthogonalProjection]

end QuotientComparison

section FiniteDimensionalSource

variable [FiniteDimensional ℝ E]

variable {n m : ℕ∞ω} [IsManifold I 1 M] [IsManifold J 1 N]
  [IsContMDiffRiemannianBundle J m V (fun y : N ↦ TangentSpace J y)]

/-- **The normal projection is smooth.** If `f` is `C^n` at `p.proj` with injective
differential there, `m + 1 ≤ n` and the ambient metric is `C^m`, then orthogonal projection onto
the normal spaces is a `C^m` self-map of the pulled-back tangent bundle `f *ᵖ TN` at `p`. Both
the base point and the ambient vector may vary. This is
`ContMDiffAt.starProjection_orthogonal_range_mfderiv`, since the normal projection is the projection
onto `(range df)ᗮ`. -/
theorem contMDiffAt_starProjection_orthogonalNormalSpace {f : K}
    {p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J))} (hf : ContMDiffAt I J n f p.proj)
    (hinj : Function.Injective (mfderiv I J f p.proj)) (hm : m + 1 ≤ n) :
    ContMDiffAt (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, V)) m
      (fun p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) ↦
        (⟨p.proj, (orthogonalNormalSpace I J f p.proj).starProjection p.snd⟩ :
          TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)))) p := by
  have hfm : ContMDiffAt I J m f p.proj := hf.of_le (le_self_add.trans hm)
  have hbase : ContMDiffAt (I.prod 𝓘(ℝ, V)) I m
      (π V ((f : M → N) *ᵖ (TangentSpace J))) p := contMDiffAt_proj _
  simp only [starProjection_orthogonalNormalSpace]
  refine (Pullback.contMDiffAt_iff f hfm).mpr ⟨hbase, ?_⟩
  exact ((hf.starProjection_orthogonal_range_mfderiv hm hinj).comp p hbase).clm_bundle_apply
    (Pullback.contMDiffAt_lift f hfm (E := fun y : N ↦ TangentSpace J y))

end FiniteDimensionalSource

/-! ### The normal bundle `ν_f` -/

variable [FiniteDimensional ℝ V] {n m : ℕ∞ω} [IsManifold I 1 M] [IsManifold J 1 N]
  [IsContMDiffRiemannianBundle J m V (fun y : N ↦ TangentSpace J y)] [IsManifold J (m + 1) N]

section UniversalProperty

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X] {k : ℕ∞ω}

end UniversalProperty

end TauCeti
