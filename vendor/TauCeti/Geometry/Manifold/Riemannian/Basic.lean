/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Riemannian/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Basic Riemannian bundle constructions

This file provides conversions between Mathlib's Riemannian bundle classes and bundled
Riemannian metrics, and records that the Riemannian norm of the differential of a `C¹` map
depends continuously on both the base point and the tangent vector. It also gives a
differentiability criterion for maps whose tangent maps preserve inner products.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle`: package the metric of a
  `C^n` Riemannian bundle.
* `Bundle.ContMDiffRiemannianMetric.InducesRiemannianDistance`: express that a smooth metric
  induces the ambient Riemannian distance.
* `Bundle.ContMDiffRiemannianMetric.ext`: smooth Riemannian metrics with the same fibrewise inner
  products are equal.
* `Bundle.ContMDiffRiemannianMetric.InducesRiemannianDistance.toIsRiemannianManifold`: a metric
  that induces the Riemannian distance makes the manifold a Riemannian manifold once its metric
  bundle is installed.
* `Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner`: the packaged metric is
  the bundle's inner product.
* `Bundle.ContMDiffRiemannianMetric.ofInnerProductSpace`: package the inner products of the
  fibres of a `C^n` Riemannian bundle, rather than those of a `RiemannianBundle` instance, as a
  `C^n` Riemannian metric; `Bundle.ContMDiffRiemannianMetric.ofInnerProductSpace_inner` says it is
  the fibre inner product.
* `Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofIsContMDiffRiemannianBundle`: forgetting
  regularity after packaging recovers the bundle's metric.
* `Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle`: conversely, installing a metric as the
  `RiemannianBundle` instance makes its inner product the fiber inner product.
* `Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero`: view a continuous Riemannian bundle as
  a `C^0` Riemannian bundle.
* `IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle`: conversely, view a `C^n`
  Riemannian bundle as a continuous Riemannian bundle.
* `IsContMDiffRiemannianBundle.vectorSpace`: the standard metric of an inner product space is
  analytic.
* `TauCeti.injective_mfderiv_of_inner_mfderiv`, `TauCeti.mdifferentiableAt_of_inner_mfderiv`: a
  map whose tangent map preserves the inner products has injective tangent map and is
  differentiable.
* `TauCeti.exists_linearIsometryEquiv_eq_mfderiv_of_isInvertible`: an invertible differential
  preserving the inner products is a linear isometric equivalence of tangent spaces.
* `ContMDiffOn.continuousOn_norm_mfderiv_apply`: the norm `‖df_z ξ‖` is jointly continuous
  in `z` and `ξ` on an open domain.
* `ContMDiffOn.continuousOn_norm_mfderiv`: for a `C¹` map `f` from an open subset of a normed space
  to a Riemannian manifold, `z ↦ ‖df_z ξ‖` is continuous.
* `ContMDiff.isClosed_setOf_norm_mfderiv_le`: for a `C¹` map `f` between manifolds whose tangent
  spaces carry continuous Riemannian metrics, the tangent vectors `v` with `‖df v‖ ≤ c‖v‖` form a
  closed subset of the tangent bundle.
* `ContMDiffOn.contDiffOn_inner_mfderiv`: for a `C^(m+1)` map `f` from an open subset of a normed
  space to a `C^m` Riemannian manifold, `z ↦ ⟪df_z ξ, df_z η⟫` is `C^m`.
* `TauCeti.fromTangentSpaceₗᵢ x`: the identification of a tangent space of a real inner product
  space with the space itself, as a linear isometry for the standard Riemannian metric. It
  evaluates as `NormedSpace.fromTangentSpace x` (`TauCeti.fromTangentSpaceₗᵢ_apply`), and its
  underlying linear equivalence is the identity (`TauCeti.fromTangentSpaceₗᵢ_toLinearEquiv`).
* `TauCeti.inner_tangentSpace_congr` and `TauCeti.norm_tangentSpace_congr`: inner products and
  norms of vectors in the tangent spaces at two equal points agree.
* `TauCeti.mfderiv_mem_ball_of_apply_eq_self`: if `f` fixes `p` and its differential at `p`
  preserves the metric there, it maps every ball around the origin of `T_p M` into itself.
* `TauCeti.Manifold.inner_tangentSpace_vectorSpace` and
  `TauCeti.Manifold.inner_mfderiv_eq_inner_mvfderiv`: the canonical identification of a tangent
  space of a real inner-product space with the model space preserves inner products, and rewrites
  inner products of `mfderiv` into `mvfderiv`.
* `ContinuousLinearMap.norm_mfderiv_iterate_apply`: for a continuous linear map `A` of a real
  inner product space, the norm of the derivative of `Aⁿ` applied to a tangent vector is the norm
  of `Aⁿ` applied to that vector.
-/

public section

open Bundle Manifold
open scoped Bundle ContDiff Manifold

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, TopologicalSpace (V b)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousConstSMul ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]

end Bundle.ContMDiffRiemannianMetric

namespace Bundle.ContMDiffRiemannianMetric

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]

end Bundle.ContMDiffRiemannianMetric

namespace Bundle.IsContinuousRiemannianBundle

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]

end Bundle.IsContinuousRiemannianBundle

namespace IsContMDiffRiemannianBundle

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- A `C^n` Riemannian bundle is a continuous Riemannian bundle. Like
`Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero`, this is a theorem rather than an instance:
the model `IB` and the smoothness `n` do not appear in its conclusion. -/
theorem toIsContinuousRiemannianBundle [IsContMDiffRiemannianBundle IB n F V] :
    IsContinuousRiemannianBundle F V := by
  obtain ⟨g, hg, hinner⟩ :=
    IsContMDiffRiemannianBundle.exists_contMDiff (IB := IB) (n := n) (F := F) (E := V)
  exact ⟨⟨g, hg.continuous, hinner⟩⟩

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [TopologicalSpace (TangentBundle I M)] [FiberBundle E (TangentSpace I : M → Type _)]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]

end Tangent

end IsContMDiffRiemannianBundle

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]

end TauCeti

section NormMFDeriv

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

end NormMFDeriv

namespace TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

end TauCeti

namespace TauCeti.Manifold

end TauCeti.Manifold
