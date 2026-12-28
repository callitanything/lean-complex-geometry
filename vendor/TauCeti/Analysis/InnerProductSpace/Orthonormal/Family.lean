/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/Orthonormal/Family.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.LinearAlgebra.Complex.Realification
public import TauCeti.LinearAlgebra.Dimension.Submodule
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.LinearAlgebra.Matrix.Module

/-!
# Coordinate isometries of orthonormal families

The synthesis map of an orthonormal family is an isometry from Euclidean coefficient space into
the ambient inner-product space. Its coordinate formula and action on the standard basis make the
identified finite-dimensional subspace directly usable in operator constructions. In the other
direction, Bessel's inequality makes the analysis map of an orthonormal family a contraction.

The orthogonal projection onto the span of a finite orthonormal family is `x ↦ ∑ᵢ ⟪vᵢ, x⟫ vᵢ`,
synthesis after analysis, that is, the frame operator of the family. So Bessel's inequality
becomes an equality on the span: `‖P x‖² = ∑ᵢ ‖⟪vᵢ, x⟫‖²`. The same formula shows that the
projection onto the span of a continuous family of orthonormal families depends continuously on
the parameter (`Orthonormal.continuous_starProjection`).

Combining an orthonormal family with the rows of a matrix `A` gives an orthonormal family exactly
when `A * Aᴴ = 1` (`Orthonormal.orthonormal_sum_smul_iff`); for square matrices this
identifies the changes of orthonormal frame with the unitary group
(`Orthonormal.orthonormal_sum_smul_iff_mem_unitaryGroup`), and a unitary change of frame
preserves and reflects orthonormality (`TauCeti.orthonormal_sum_smul_iff_of_mem_unitaryGroup`).
In particular two real orthonormal frames of the same subspace differ by the orthogonal overlap
matrix `(⟪τ i, τ' j⟫)`, of determinant `±1` (`Orthonormal.det_inner_eq_one_or_eq_neg_one`).

A `k`-dimensional subspace `U` that meets each member `X j` of a family of subspaces in dimension
at least `j + 1` is spanned by an orthonormal family `v` with `v j ∈ X j`
(`TauCeti.exists_orthonormal_mem_span_eq`): choose the vectors one at a time, each orthogonal to
the ones before.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Orthonormal

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] {v : ι → E}

/-- The orthogonal projection onto the span `U` of a finite orthonormal family is
`x ↦ ∑ᵢ ⟪vᵢ, x⟫ vᵢ`. -/
theorem starProjection_apply_eq_sum (hv : Orthonormal 𝕜 v) {U : Submodule 𝕜 E}
    [U.HasOrthogonalProjection] (hU : Submodule.span 𝕜 (Set.range v) = U) (x : E) :
    U.starProjection x = ∑ i, ⟪v i, x⟫_𝕜 • v i := by
  subst hU
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    fun w hw ↦ ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hw
  simp [inner_sum, inner_smul_right, inner_sub_left, hv.inner_left_fintype]

end Orthonormal

namespace TauCeti

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι] {v : ι → E}

end TauCeti

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι]

namespace TauCeti

open Module (finrank)

end TauCeti
