/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/GramSchmidt/Ortho.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family

/-!
# The Gram-Schmidt process: coefficients, regularity, and projections

Mathlib's `InnerProductSpace.gramSchmidt_triangular` records that, in the basis `b` it is fed,
`gramSchmidt 𝕜 b i` has no component along `b j` for `i < j`.  This file supplies the diagonal
companion: the component along `b i` itself is `1`, because the Gram-Schmidt step subtracts from
`b i` only vectors spanned by the earlier basis vectors.  Together the two say that the matrix of
the Gram-Schmidt process is lower unitriangular.

The file also proves that the Gram-Schmidt process, normalized or not, depends continuously on its
input at every linearly independent family. Only an initial segment of the input has to be
linearly independent: for the `n`-th Gram-Schmidt vector, the inputs strictly before `n`; for the
`n`-th normalized one, the inputs up to and including `n`, as in Mathlib's
`InnerProductSpace.gramSchmidt_ne_zero_coe`. Likewise only the inputs up to and including `n`
have to vary continuously, since the `n`-th vector does not depend on later inputs. This
independence keeps every denominator `‖gramSchmidt 𝕜 f i‖ ^ 2`, `i < n`, of the recursive formula
`gramSchmidt_def''` away from zero, so continuity follows by well-founded induction on the index.
This is what makes orthonormalization a continuous retraction of linearly independent frames onto
orthonormal ones.
The induction is the fixed-space form of the sectionwise argument of Patrick Massot and Michael
Rothgang in Mathlib PR [#26221](https://github.com/leanprover-community/mathlib4/pull/26221), which
`ContinuousWithinAt.gramSchmidt_bundle` adapts to continuous Riemannian vector bundles.

The same recursion preserves real smoothness under the same hypotheses: the norm
is smooth away from zero, and each denominator stays nonzero. This also applies to complex
inner-product spaces, with smoothness taken over `ℝ`.

Projection onto the span of a finite family is the sum of the rank-one operators of its
normalized Gram-Schmidt vectors, including any zero vectors. This gives a formula that
continues to hold when the input family loses rank.

Linear isometries commute with the Gram-Schmidt process, normalized or not.

## Main results

* `Module.Basis.repr_gramSchmidt_self_eq_one` — the Gram-Schmidt process leaves the coefficient of a
  basis vector along itself equal to `1`.
* `InnerProductSpace.gramSchmidt_eq_self_of_inner_eq_zero`,
  `InnerProductSpace.gramSchmidtNormed_eq_self_of_inner_eq_zero` — the process fixes an input
  (unit) vector orthogonal to all earlier inputs, so it fixes an orthonormal initial segment.
* `ContinuousWithinAt.gramSchmidt`, `ContinuousWithinAt.gramSchmidtNormed` — Gram-Schmidt applied to
  a family of vectors depending continuously on a parameter, up to the index, is continuous at
  every parameter where the relevant initial segment of the family is linearly independent, with
  `ContinuousAt`, `ContinuousOn` and `Continuous` variants for the normalized process.
* `TauCeti.inner_gramSchmidt_eq_inner_of_inner_eq_zero`, `TauCeti.norm_gramSchmidt_le_norm`,
  `TauCeti.norm_gramSchmidt_mem_Icc_of_inner_eq_zero` — pairing with a vector orthogonal to the
  earlier inputs is unchanged by Gram-Schmidt, giving a lower norm bound; the original input
  always gives an upper norm bound.
* `InnerProductSpace.exists_norm_gramSchmidt_le_norm_of_mem_span_int` — a nonzero integer
  combination of a family is at least as long as one of its Gram–Schmidt residuals, so the
  shortest residual of a lattice basis bounds the lattice's minimum from below.
* `InnerProductSpace.inner_gramSchmidt_eq_norm_sq`,
  `InnerProductSpace.inner_gramSchmidtNormed_eq_norm`,
  `InnerProductSpace.inner_gramSchmidtOrthonormalBasis_eq_norm`,
  `InnerProductSpace.gramSchmidtOrthonormalBasis_det_eq_prod_norm` — pairing the residual,
  normalized vector, or `gramSchmidtOrthonormalBasis` vector with its original input gives its
  squared norm or its residual norm, and the coordinate determinant in
  `gramSchmidtOrthonormalBasis` is the product of the residual norms.
* `ContDiffWithinAt.gramSchmidt`, `ContDiffWithinAt.gramSchmidtNormed` — the corresponding real
  smoothness statements, with at-point, on-set and global versions for the normalized process.
* `LinearIsometry.map_gramSchmidt`, `LinearIsometry.map_gramSchmidtNormed` — a linear isometry
  maps the (normalized) Gram-Schmidt frame of a family to that of its image.
* `InnerProductSpace.gramSchmidt_comp_orderIso` — reindexing a family along an order isomorphism
  commutes with `gramSchmidt`.
-/

public section

open Finset InnerProductSpace Module Topology

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

end TauCeti

namespace LinearIsometry

open InnerProductSpace Finset

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [LinearOrder ι] [LocallyFiniteOrderBot ι]

end LinearIsometry

namespace InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

attribute [local instance] IsWellOrder.toHasWellFounded

end InnerProductSpace

section Continuity

open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
variable {X : Type*} [TopologicalSpace X] {v : ι → X → E} {s : Set X} {x : X}

attribute [local instance] IsWellOrder.toHasWellFounded

end Continuity

section Smoothness

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
  {v : ι → F → E} {s : Set F} {x : F} {n : WithTop ℕ∞}

attribute [local instance] IsWellOrder.toHasWellFounded

end Smoothness

section Projection

open InnerProductSpace Set

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]

/-- Projection onto the span of a finite family is the sum of the rank-one operators
associated to its normalized Gram–Schmidt vectors, including the zero vectors. -/
theorem InnerProductSpace.starProjection_eq_sum_rankOne_gramSchmidtNormed (v : ι → E)
    {U : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    (hU : Submodule.span 𝕜 (range v) = U) :
    U.starProjection =
      ∑ i, rankOne 𝕜 (gramSchmidtNormed 𝕜 v i) (gramSchmidtNormed 𝕜 v i) := by
  classical
  subst hU
  have hspan : Submodule.span 𝕜
      (range fun i : {i | gramSchmidtNormed 𝕜 v i ≠ 0} ↦ gramSchmidtNormed 𝕜 v i) =
      Submodule.span 𝕜 (range v) := by
    rw [← span_gramSchmidt 𝕜 v, ← span_gramSchmidtNormed_range (𝕜 := 𝕜) v]
    apply le_antisymm
    · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact mem_range_self _)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      by_cases hi : gramSchmidtNormed 𝕜 v i = 0
      · simpa only [SetLike.mem_coe, hi] using (Submodule.zero_mem
          (Submodule.span 𝕜
            (range fun i : {i | gramSchmidtNormed 𝕜 v i ≠ 0} ↦ gramSchmidtNormed 𝕜 v i)))
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  ext x
  rw [(gramSchmidtNormed_orthonormal' (𝕜 := 𝕜) v).starProjection_apply_eq_sum hspan]
  simp only [_root_.sum_apply, rankOne_apply]
  simp only [Set.mem_ofPred_eq]
  rw [← Finset.sum_subtype (Finset.univ.filter fun i ↦ gramSchmidtNormed 𝕜 v i ≠ 0)
    (by simp) (fun i ↦ inner 𝕜 (gramSchmidtNormed 𝕜 v i) x • gramSchmidtNormed 𝕜 v i)]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
    have hzero : gramSchmidtNormed 𝕜 v i = 0 := by simpa using hi
    simp [hzero]

end Projection
