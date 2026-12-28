/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/SmoothEmbedding/NormalSpace/Riemannian.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Representative
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Normal.Bundle

/-!
# Orthogonal representatives of normal classes

For a smooth embedding into a manifold whose tangent spaces carry a Riemannian metric, every
intrinsic normal class has a unique representative orthogonal to the tangent space of the
embedded submanifold. This identifies the intrinsic normal space with the orthogonal complement
of the embedded tangent space, as the complement representatives
(`TauCeti.SmoothEmbedding.complementRepresentative`) of the orthogonal complement. Together with the
differential it splits the ambient tangent space orthogonally as `T_x M × (N_f)_x ≃ T_(f x) N`,
`(v, ν) ↦ df_x v + r(ν)` (`TauCeti.SmoothEmbedding.tangentProdNormalEquiv`).

The metric also induces a quotient norm on each normal space
(`TauCeti.SmoothEmbedding.normalSpaceNormedAddCommGroup`), whose topology is the quotient topology.
It is not an instance, since it depends on the metric; it serves to differentiate functions on a
normal space.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 6.24.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.SmoothEmbedding

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω}

variable [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

private theorem isTopCompl_tangentRange_orthogonal
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0) :
    Submodule.IsTopCompl (f.isImmersion.tangentRange x hn)
      (Submodule.orthogonal (f.isImmersion.tangentRange x hn)) := by
  have hclosed : IsClosed
      (f.isImmersion.tangentRange x hn : Set (TangentSpace J (f x))) :=
    f.isImmersion.isClosed_tangentRange x hn
  let : CompleteSpace (f.isImmersion.tangentRange x hn) := hclosed.completeSpace_coe
  exact (f.isImmersion.tangentRange x hn).isTopCompl_orthogonal

/-- Orthogonal representatives identify an intrinsic normal space with the orthogonal complement
of the embedded tangent space in the ambient tangent space. -/
def normalSpaceOrthogonalComplementEquiv
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0) :
    f.isImmersion.NormalSpace x hn ≃L[ℝ] Submodule.orthogonal (f.isImmersion.tangentRange x hn) :=
  f.normalSpaceComplementEquiv x hn (isTopCompl_tangentRange_orthogonal f x hn)

/-- The inverse orthogonal-representative equivalence takes the normal class of the given
orthogonal vector. -/
@[simp]
theorem normalSpaceOrthogonalComplementEquiv_symm_apply
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0)
    (v : Submodule.orthogonal (f.isImmersion.tangentRange x hn)) :
    (f.normalSpaceOrthogonalComplementEquiv x hn).symm v =
      f.isImmersion.normalClass x hn v :=
  f.normalSpaceComplementEquiv_symm_apply x hn _ v

/-- The orthogonal representative of the class of an ambient tangent vector is its projection
onto the orthogonal complement of the embedded tangent space. -/
@[simp]
theorem normalSpaceOrthogonalComplementEquiv_normalClass
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0)
    (v : TangentSpace J (f x)) :
    f.normalSpaceOrthogonalComplementEquiv x hn (f.isImmersion.normalClass x hn v) =
      (Submodule.orthogonal (f.isImmersion.tangentRange x hn)).orthogonalProjectionOnto v := by
  apply (f.normalSpaceOrthogonalComplementEquiv x hn).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply,
    normalSpaceOrthogonalComplementEquiv_symm_apply]
  apply (f.isImmersion.normalClass_eq_iff x hn _ _).mpr
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
    sub_sub_cancel]
  exact (f.isImmersion.tangentRange x hn).starProjection_apply_mem v

/-- The unique tangent vector orthogonal to the embedded tangent space which represents an
intrinsic normal class. -/
def normalRepresentative (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0) :
    f.isImmersion.NormalSpace x hn →L[ℝ] TangentSpace J (f x) :=
  f.complementRepresentative x hn (isTopCompl_tangentRange_orthogonal f x hn)

/-- The normal representative is the orthogonal vector given by the orthogonal-representative
equivalence. -/
theorem normalRepresentative_apply
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0) (v : f.isImmersion.NormalSpace x hn) :
    f.normalRepresentative x hn v = f.normalSpaceOrthogonalComplementEquiv x hn v :=
  f.complementRepresentative_apply x hn _ v

/-- The representative of an ambient tangent class is its orthogonal projection to the normal
directions. -/
@[simp]
theorem normalRepresentative_normalClass
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0)
    (v : TangentSpace J (f x)) :
    f.normalRepresentative x hn (f.isImmersion.normalClass x hn v) =
      (Submodule.orthogonal (f.isImmersion.tangentRange x hn)).starProjection v := by
  rw [normalRepresentative_apply, normalSpaceOrthogonalComplementEquiv_normalClass,
    Submodule.coe_orthogonalProjectionOnto_apply]

/-- Taking the normal class of its orthogonal representative recovers the original class. -/
@[simp]
theorem normalClass_normalRepresentative
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0)
    (v : f.isImmersion.NormalSpace x hn) :
    f.isImmersion.normalClass x hn (f.normalRepresentative x hn v) = v :=
  f.normalClass_complementRepresentative x hn _ v

omit [FiniteDimensional ℝ V] in
/-- The orthogonal complement of the tangent range of an embedding is its normal space
`TauCeti.orthogonalNormalSpace` as an immersion. -/
theorem orthogonal_tangentRange_eq_orthogonalNormalSpace (f : SmoothEmbedding I J n M N) (x : M)
    (hn : n ≠ 0) : (f.isImmersion.tangentRange x hn)ᗮ = orthogonalNormalSpace I J f x := by
  rw [orthogonalNormalSpace_def]
  refine congrArg _ (Submodule.ext fun v ↦ ?_)
  simp only [Manifold.IsImmersion.mem_tangentRange_iff, LinearMap.mem_range,
      ContinuousLinearMap.coe_coe]

/-- The orthogonal representative of the normal class of an ambient vector is its orthogonal
projection onto the normal space `TauCeti.orthogonalNormalSpace`. -/
theorem normalRepresentative_normalClass_eq_starProjection_orthogonalNormalSpace
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0) (v : TangentSpace J (f x)) :
    f.normalRepresentative x hn (f.isImmersion.normalClass x hn v) =
      (orthogonalNormalSpace I J f x).starProjection v := by
  simp only [normalRepresentative_normalClass, orthogonal_tangentRange_eq_orthogonalNormalSpace]

section QuotientComparison

/-! The target `T_{f x} N ⧸ LinearMap.range (mfderiv I J f x).toLinearMap` of
`TauCeti.orthogonalNormalSpaceEquivQuotient` is the normal space `f.isImmersion.NormalSpace x hn`
of an embedding by definition: `NormalSpace` is the quotient by `tangentRange`, and `tangentRange`
is the range of the differential, both exposed definitions. The statements below use this
definitional equality to pass between the two types, and the proofs then rewrite `normalClass` to
the quotient map by `Manifold.IsImmersion.normalClass_def`. -/

end QuotientComparison

end TauCeti.SmoothEmbedding
