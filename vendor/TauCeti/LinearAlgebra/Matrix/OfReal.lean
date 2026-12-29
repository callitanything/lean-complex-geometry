/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/Matrix/OfReal.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Real matrices as complex matrices

A real matrix `N` is viewed as a complex matrix through the entrywise coercion
`N.map ((↑) : ℝ → ℂ)`. This file records that a real orthogonal matrix is unitary, a real
symmetric matrix Hermitian and a real positive definite matrix positive definite as a complex
matrix, that the determinant does not change, and how the real Gram matrix `Re (Mᴴ M)` of the
columns of a complex matrix `M` behaves: it transforms by congruence under a real change of basis,
and it is positive definite when `Mᴴ M` is, in particular when `M` has independent columns. The
imaginary part `Im (Mᴴ M)`, the matrix of the symplectic form `Im ⟪·, ·⟫` on the columns,
transforms by the same congruence. For a symmetric complex matrix `Ω`, the imaginary part is
`Im Ω = (Ω - Ωᴴ) / 2i`, and the purely imaginary scalar matrix `i·1` has `(i·1)ᴴ = -(i·1)`. The
real and imaginary parts `X` and `Y` of a unitary matrix `X + i Y` satisfy `Xᵀ Y = Yᵀ X`, and if
`X + i Y` is invertible then so is `X + s Y` for some real `s`.

## Main results

* `Matrix.map_ofReal_mul_transpose_map_ofReal_eq_one`: an orthogonal real matrix `O` satisfies
  `O Oᵀ = 1` as a complex matrix.
* `Matrix.map_ofReal_mem_unitaryGroup`: an orthogonal real matrix is unitary.
* `Matrix.conjTranspose_map_ofReal`: a real matrix has `Xᴴ = Xᵀ` as a complex matrix.
* `Matrix.transpose_mul_eq_transpose_mul_of_mem_unitaryGroup`: the real and imaginary parts of a
  unitary frame `X + i Y` satisfy `Xᵀ Y = Yᵀ X`, so the frame spans a Lagrangian.
* `Matrix.IsHermitian.map_ofReal`: a real symmetric matrix is Hermitian.
* `Matrix.IsHermitian.map_re_map_ofReal`: a Hermitian symmetric complex matrix is real.
* `Matrix.map_im_map_ofReal_of_transpose_eq`: for a symmetric complex matrix `Ω`, the complex
  matrix of `Im Ω` is `(Ω - Ωᴴ) / 2i`.
* `Matrix.conjTranspose_I_smul_one`: the conjugate transpose of `i·1` is `-(i·1)`.
* `Matrix.map_ofReal_mul`, `Matrix.map_ofReal_mulVec`, `Matrix.map_ofReal_one`,
  `Matrix.trace_map_ofReal`: the entrywise coercion is multiplicative, commutes with `mulVec`,
  preserves the identity and commutes with the trace.
* `Matrix.mulVec_re`, `Matrix.mulVec_im`: a real matrix acts on the real and imaginary parts of a
  complex vector separately.
* `Matrix.norm_re_map_ofReal_mulVec_le`: for the `L∞` operator norm, a real matrix `A` scales the
  sup norm of the real parts of a complex vector by at most `‖A‖`.
* `Matrix.im_dotProduct_map_ofReal_mulVec_star`: the imaginary part of `zᵀ X (conj w)` for a real
  matrix `X`, in terms of the real and imaginary parts of `z` and `w`.
* `Matrix.isUnit_map_ofReal_iff`: a real matrix is invertible exactly when it is invertible as a
  complex matrix.
* `Matrix.det_map_ofReal`: the determinant of a real matrix is unchanged as a complex matrix.
* `Matrix.exists_det_add_smul_ne_zero`: if `X + i Y` is invertible, with `X` and `Y` real, then
  so is `X + s Y` for some real `s`.
* `Matrix.det_ne_zero_of_forall_eq_mul_ofReal`: a nonzero complex multiple of a real matrix with
  nonzero determinant has nonzero determinant.
* `Matrix.map_re_conjTranspose_mul_self_mul_map_ofReal`: the real Gram matrix of `M N` for a real
  matrix `N` is `Nᵀ Re (Mᴴ M) N`.
* `Matrix.map_im_conjTranspose_mul_self_mul_map_ofReal`: likewise, the imaginary part of the Gram
  matrix of `M N` is `Nᵀ Im (Mᴴ M) N`.
* `Matrix.PosDef.map_re`: the real part of a positive definite complex matrix is positive
  definite.
* `Matrix.dotProduct_map_ofReal_mulVec`: the complex quadratic form of a real symmetric matrix at
  `a + i b` is `aᵀ Y a + bᵀ Y b`.
* `Matrix.PosDef.map_ofReal`: a real positive definite matrix is positive definite as a complex
  matrix.
* `TauCeti.Matrix.posDef_map_ofReal_iff`: positive definiteness over `ℝ` and over `ℂ` agree,
  for any index type.
* `Matrix.PosDef.map_re_conjTranspose_mul_self`: the real Gram matrix of a complex matrix with
  independent columns is positive definite.
* `Matrix.PosSemidef.map_re`: the real part of a positive semidefinite complex matrix, over any
  index type, is positive semidefinite.
* `Matrix.PosSemidef.map_ofReal`: a real positive semidefinite matrix, over any index type, is
  positive semidefinite as a complex matrix.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {l m n : Type*}

section linftyOp

open scoped Matrix.Norms.Operator

end linftyOp

/-- The determinant of the complex image of a real matrix is the image of its determinant. -/
@[simp]
theorem det_map_ofReal [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    (M.map ((↑) : ℝ → ℂ)).det = M.det :=
  (Complex.ofRealHom.map_det M).symm

/-- A complex matrix whose entries are `c ≠ 0` times those of a real matrix with nonzero
determinant has nonzero determinant. -/
theorem det_ne_zero_of_forall_eq_mul_ofReal [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    {B : Matrix n n ℝ} {c : ℂ} (hc : c ≠ 0) (h : ∀ i j, A i j = c * B i j) (hB : B.det ≠ 0) :
    A.det ≠ 0 := by
  rw [show A = c • B.map ((↑) : ℝ → ℂ) from ext fun i j ↦ by simp [h], det_smul, det_map_ofReal]
  exact mul_ne_zero (pow_ne_zero _ hc) (Complex.ofReal_ne_zero.2 hB)

end Matrix
