/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/Matrix/SpecialLinearGroup/Diagonal/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Diagonal matrices in the special linear group

The diagonal torus of `SL_n` is the preimage of the diagonal torus of `GL_n`. A unit in a
commutative ring also defines a determinant-one diagonal matrix by placing the unit and its
inverse in two distinct diagonal positions. This generalizes Mathlib's field-valued
`Matrix.SpecialLinearGroup.diag2n` construction. The coordinate-separation predicate records
whether determinant-one diagonal matrices can distinguish every pair of coordinate lines;
a unit whose square is not one supplies such separation. Conjugation `g ↦ diag(1, d) g diag(1, d)⁻¹`
by the invertible, not necessarily determinant-one, diagonal matrix `diag(1, d)` is an
endomorphism of `SL₂`.

## Main declarations

* `Matrix.SpecialLinearGroup.diag2nUnit`: the two-coordinate diagonal matrix attached to a unit.
* `Matrix.SpecialLinearGroup.diagonalTorus`: the diagonal torus of `SL_n`.
* `Matrix.SpecialLinearGroup.apply_self_ne_zero_of_mem_diagonalTorus`: the diagonal entries of an
  element of the diagonal torus are nonzero.
* `Matrix.SpecialLinearGroup.DiagonalTorusSeparatesCoordinates`: coordinate separation by the torus.
* `Matrix.SpecialLinearGroup.diagonalTorusSeparatesCoordinates_of_exists_sq_ne_one`: a sufficient
  condition for coordinate separation over a commutative ring.
* `Matrix.SpecialLinearGroup.center_le_diagonalTorus` and
  `Matrix.SpecialLinearGroup.diagonalTorus_two_eq_center_iff`: the centre of `SL_n` lies in the
  diagonal torus, and in rank two the two agree exactly when every unit has square one.
* `Matrix.GeneralLinearGroup.exists_toGL_mul_eq`: every invertible matrix is a determinant-one
  matrix times a diagonal matrix.
* `Matrix.GeneralLinearGroup.slFactor`: in rank two, the explicit determinant-one factor `g` of
  `γ = g diag(1, det γ)` (`Matrix.GeneralLinearGroup.toGL_slFactor_mul_diagGL`).
* `Matrix.SpecialLinearGroup.map_diag2nUnit`: naturality under a ring homomorphism.
* `Matrix.SpecialLinearGroup.diag2nUnit_decompose`: a two-coordinate unit diagonal matrix is a
  product of six transvections.
* `Matrix.SpecialLinearGroup.diag2n_decompose`: a two-coordinate diagonal matrix over a field is
  a product of six transvections.
* `Matrix.SpecialLinearGroup.conjDiagonal`: conjugation `g ↦ diag(1, d) g diag(1, d)⁻¹` of `SL₂`
  by the element `Matrix.GeneralLinearGroup.diagonal ![1, d]` of `GL₂`, for a unit `d`, with its
  inverse
  `conjDiagonal d⁻¹` and its naturality (`Matrix.SpecialLinearGroup.map_conjDiagonal`).

## References

The definition of `diag2nUnit` and its determinant proof generalize and are adapted from Mathlib's
`Matrix.SpecialLinearGroup.diag2n`.
-/

public section

namespace TauCeti

universe u v w

noncomputable section

/-- The determinant-one diagonal matrix with a unit in position `i`, its inverse in position
`j`, and ones in every other position. This generalizes Mathlib's
`Matrix.SpecialLinearGroup.diag2n`; the determinant proof is adapted from that construction. -/
noncomputable def _root_.Matrix.SpecialLinearGroup.diag2nUnit {R : Type u} [CommRing R]
    {m : Type v} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j)
    (a : Rˣ) : Matrix.SpecialLinearGroup m R :=
  ⟨Matrix.diagonal (fun r ↦
      if r = i then (a : R) else if r = j then ((a⁻¹ : Rˣ) : R) else 1), by
    rw [Matrix.det_diagonal]
    simp [Finset.prod_ite, hij.symm,
      Finset.card_eq_one (s := {r : m | r = i}).2 ⟨i, by grind⟩]⟩

/-- The matrix underlying `diag2nUnit` is its defining diagonal matrix. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.diag2nUnit_coe {R : Type u} [CommRing R]
    {m : Type v} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j) (a : Rˣ) :
    (Matrix.SpecialLinearGroup.diag2nUnit hij a).val = Matrix.diagonal (fun r ↦
      if r = i then (a : R) else if r = j then ((a⁻¹ : Rˣ) : R) else 1) :=
  by rw [Matrix.SpecialLinearGroup.diag2nUnit]

/-- Over a field, the unit construction specializes to Mathlib's two-coordinate diagonal
matrix. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.diag2nUnit_mk0 {K : Type u} [Field K]
    {m : Type v} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j)
    (b : K) (hb : b ≠ 0) :
    Matrix.SpecialLinearGroup.diag2nUnit hij (Units.mk0 b hb) =
      Matrix.SpecialLinearGroup.diag2n hij b hb := by
  apply Subtype.ext
  simp [Matrix.SpecialLinearGroup.diag2nUnit_coe, Matrix.SpecialLinearGroup.diag2n_coe,
    Units.val_mk0, Units.val_inv_eq_inv_val]

/-- A two-coordinate unit diagonal matrix is a product of six transvections.
The factorization and proof generalize and are adapted from Mathlib's
`Matrix.SpecialLinearGroup.diag2_decompose`. -/
theorem _root_.Matrix.SpecialLinearGroup.diag2nUnit_decompose
    {R : Type u} [CommRing R]
    {m : Type v} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j) (a : Rˣ) :
    Matrix.SpecialLinearGroup.diag2nUnit hij a =
      Matrix.SpecialLinearGroup.transvection hij (a : R) *
        Matrix.SpecialLinearGroup.transvection hij.symm (-((a⁻¹ : Rˣ) : R)) *
        Matrix.SpecialLinearGroup.transvection hij (a : R) *
        Matrix.SpecialLinearGroup.transvection hij (-1) *
        Matrix.SpecialLinearGroup.transvection hij.symm 1 *
        Matrix.SpecialLinearGroup.transvection hij (-1) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.diag2nUnit_coe,
    Matrix.SpecialLinearGroup.transvection_coe]
  ext p q
  simp only [Matrix.mul_add, mul_one, Matrix.add_mul, one_mul, Matrix.single_mul_single_same,
    mul_neg, Units.mul_inv,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, add_zero, neg_mul, Units.inv_mul, neg_neg,
    ne_eq, hij, not_false_eq_true,
    Matrix.single_mul_single_of_ne, Matrix.add_apply]
  by_cases hpi : p = i <;> by_cases hpj : p = j <;>
    by_cases hqi : q = i <;> by_cases hqj : q = j
  all_goals simp_all [Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply, eq_comm]

/-- A two-coordinate diagonal matrix over a field is a product of six transvections. -/
theorem _root_.Matrix.SpecialLinearGroup.diag2n_decompose {K : Type u} [Field K]
    {m : Type v} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j)
    (a : K) (ha : a ≠ 0) :
    Matrix.SpecialLinearGroup.diag2n hij a ha =
      Matrix.SpecialLinearGroup.transvection hij a *
        Matrix.SpecialLinearGroup.transvection hij.symm (-a⁻¹) *
        Matrix.SpecialLinearGroup.transvection hij a *
        Matrix.SpecialLinearGroup.transvection hij (-1) *
        Matrix.SpecialLinearGroup.transvection hij.symm 1 *
        Matrix.SpecialLinearGroup.transvection hij (-1) := by
  simpa only [Matrix.SpecialLinearGroup.diag2nUnit_mk0, Units.val_mk0,
    Units.val_inv_eq_inv_val] using
    Matrix.SpecialLinearGroup.diag2nUnit_decompose hij (Units.mk0 a ha)

section slFactor

variable {R : Type u} [CommRing R]

end slFactor

end

end TauCeti

open Matrix TauCeti

namespace Matrix.SpecialLinearGroup

universe u

noncomputable section

variable {R : Type u} {n : ℕ} [CommRing R]

end

end Matrix.SpecialLinearGroup

namespace Matrix.SpecialLinearGroup

open scoped MatrixGroups
open TauCeti

variable {R : Type*} [CommRing R]

end Matrix.SpecialLinearGroup
