/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/ContDiff/Matrix.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import TauCeti.Analysis.Calculus.ContDiff.BoundedDerivatives
import Mathlib.LinearAlgebra.Matrix.Bilinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Mul
public import Mathlib.Data.Sym.Card
public import Mathlib.Order.Sym2

/-!
# Smoothness of determinants, adjugates and products

The determinant of a square matrix is a polynomial in its entries, so a matrix-valued map whose
entries are `C^n` has a `C^n` determinant. This is the `C^n` counterpart of Mathlib's
`Continuous.matrix_det`, and holds at every regularity, including analytic regularity, globally
(`ContDiff.matrix_det`), on a set (`ContDiffOn.matrix_det`) and at a point
(`ContDiffAt.matrix_det`); for analytic entries the determinant is analytic
(`AnalyticAt.matrix_det`). Likewise analytic entries give analytic entries of products
(`AnalyticAt.matrix_mul_apply`) and matrix-vector products (`AnalyticAt.matrix_mulVec_apply`), of
adjugates (`AnalyticAt.matrix_adjugate`) and, where the determinant does not vanish, of inverses
over a normed field (`AnalyticAt.matrix_inv_apply`). Filling in a symmetric matrix from its
upper-triangular entries is analytic (`AnalyticAt.matrix_ofUpperEntries_apply`,
`Matrix.analyticAt_ofUpperEntries`).

Each entry of the adjugate is the determinant of a matrix whose entries are entries of the
original matrix or constants, so the adjugate of such a map again has `C^n` entries
(`ContDiff.matrix_adjugate`, `ContDiffOn.matrix_adjugate` and `ContDiffAt.matrix_adjugate`), the
`C^n` counterpart of Mathlib's `Continuous.matrix_adjugate`.

The Leibniz expansion of the determinant also bounds its iterated derivatives by those of the
entries (`TauCeti.norm_iteratedFDeriv_det_le`), and likewise for the entries of the adjugate
(`TauCeti.norm_iteratedFDeriv_adjugate_apply_le`). Dividing by a determinant through the adjugate
is how a cutoff is divided by an invertible matrix symbol, as in microlocal elliptic regularity
for systems.

Matrix multiplication on arrays of entries is a continuous bilinear map
(`TauCeti.matrixMulCLM`), so the product of two matrix-valued maps that are smooth with bounded
derivatives entrywise is again smooth with bounded derivatives entrywise
(`TauCeti.matrix_mul_mem_smoothBoundedDerivatives`).
-/

public section

variable {𝕜 E 𝔸 ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] [Fintype ι] [DecidableEq ι] {n : WithTop ℕ∞}
  {s : Set E}

/-- A matrix-valued map whose entries are `C^n` on a set has a determinant that is `C^n` there. -/
theorem ContDiffOn.matrix_det {M : E → Matrix ι ι 𝔸}
    (hM : ∀ i j, ContDiffOn 𝕜 n (fun x ↦ M x i j) s) :
    ContDiffOn 𝕜 n (fun x ↦ (M x).det) s := by
  simp_rw [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hM _ _)

namespace TauCeti

variable [NormOneClass 𝔸]

section MatrixMul

variable {l m o : Type*} [Fintype l] [Fintype m] [Fintype o] [CompleteSpace 𝕜]

open Matrix

end MatrixMul

end TauCeti
