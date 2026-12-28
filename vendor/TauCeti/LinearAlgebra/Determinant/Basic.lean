/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/Determinant/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Determinant transformation laws, evaluation, and determinants of updated rows

Precomposing an alternating form of top degree with an endomorphism `φ` multiplies it by
`LinearMap.det φ`, and — the direction that is actually used — a *nonzero* form merely known to be
*scaled* by some `d` thereby identifies `d` as the determinant, without computing it, as soon as
scalars cancel against nonzero vectors of the codomain (`IsCancelMulZero R` and
`Module.IsTorsionFree R N`; see the implementation notes, where `ω ≠ 0` alone is shown to be
insufficient). This file records that law in three vocabularies: for
an `AlternatingMap` indexed by a basis' index type, for an alternating bilinear form on a rank-two
module, and for the standard-basis determinant form under matrix multiplication. It also
identifies evaluation of the row determinant form on a family of linear functionals with the
determinant of their evaluation matrix. Ideal membership of these determinants extends from
a set of rows to its linear span.

Mathlib's `Module.Basis.det_comp` is the case `ω = b.det` of the first statement. The step taken
here is that every top-degree alternating form is a multiple of `b.det`
(`AlternatingMap.eq_basis_det_smulRight`), so the same law holds for all of them; that is what
makes the converse available for a form supplied by something other than a basis, such as a
pairing.

The file also records one identity for the determinant of a matrix with one row replaced,
alongside Mathlib's `Matrix.det_updateRow_add` and `Matrix.det_updateRow_smul`: Jacobi's formula
in row form, that rescaling one row entry by entry along a fixed vector of factors and summing the
results over the rows multiplies the determinant by the total of the factors.

It also records facts used to compute ideals of maximal minors: the determinant in a product
basis of a block-diagonal family, and of a family that becomes block diagonal after a permutation,
and Cramer's rule for an endomorphism of a free module of finite rank. On a free module of rank
one, every endomorphism is multiplication by its determinant.

Over a field in which `-1` is not a square, such as `ℝ`, a vector space carrying an endomorphism
`J` with `J * J = -1`, a complex structure, has even dimension, by comparing `det J ^ 2` with
`det (-1)`.

Finally, it records the Weinstein–Aronszajn identity `det (1 + X ∘ₗ Y) = det (1 + Y ∘ₗ X)` for
linear maps `X` and `Y` between two free modules of finite rank, possibly of different ranks.

## Main results

* `AlternatingMap.eq_basis_det_smulRight`: `ω = b.det.smulRight (ω b)` for `ω` of top degree.
* `AlternatingMap.compLinearMap_eq_det_smul`: `ω ∘ φ = det φ • ω` for `ω` of top degree.
* `LinearMap.det_eq_of_compLinearMap_eq_smul`: if `ω ≠ 0` and `ω ∘ φ = d • ω` then `det φ = d`,
  for `R` cancellative and `N` torsion-free.
* `LinearMap.IsAlt.compl₁₂_self_eq_det_smul` and `LinearMap.det_eq_of_compl₁₂_self_eq_smul`: the
  same two statements for an alternating bilinear form on a module of rank two.
* `LinearMap.det_eq_of_compl₁₂_self_eq_smul_of_separatingLeft`: the recovery statement over any
  commutative ring, for a left-separating form.
* `LinearMap.det_mul_det_eq_of_compl₁₂_eq_smul`: if a pairing `B` identifies `M'` with the dual of
  a finite free module `M` and `B (F x) (F' y) = c • B x y`, then `det F * det F' = c ^ finrank M`.
* `Matrix.detRowAlternating_mulVec`: multiplication by a square matrix scales the
  standard-basis determinant form by the matrix determinant.
* `Matrix.detRowAlternating_apply`: the row determinant form evaluated on a family of rows is
  the determinant of the matrix with those rows.
* `Matrix.detRowAlternating_pi_apply`: evaluating the row determinant form on a family of
  linear functionals gives the determinant of their evaluation matrix.
* `Matrix.detRowAlternating_compLinearMap_pi_apply`: the same evaluation in multilinear-map
  vocabulary after precomposition with the family of functionals.
* `TauCeti.det_mem_of_mem_span`: ideal membership of evaluation determinants extends from
  a set of rows to its linear span.
* `Matrix.sum_det_updateRow_mul_row`: Jacobi's formula for a determinant, in row form.
* `Matrix.det_mul_column_intCast`: scaling every row `i` of an integer matrix by `d i`
  multiplies the determinant by `∏ i, d i`, over any commutative ring.
* `LinearMap.det_one_add_comp_comm`, `LinearMap.det_one_sub_comp_comm`: the Weinstein–Aronszajn
  identity `det (1 ± X ∘ₗ Y) = det (1 ± Y ∘ₗ X)` for linear maps between free modules of finite
  rank.
* `LinearEquiv.det_eq_pow_of_forall_eq_smul`: an automorphism acting as multiplication by a unit
  `c` has determinant `c ^ finrank R V`.
* `LinearEquiv.det_ker_eq_bot_of_finrank_le_one`: the determinant kernel is trivial in
  dimension at most one.
* `Module.End.even_finrank_of_mul_self_eq_neg_one`: a vector space over a field in which `-1` is
  not a square, with an endomorphism squaring to `-1`, has even dimension.
* `Module.Basis.det_comp_eq_mul`: `b'.det (f ∘ v) = b'.det (f ∘ b) * b.det v` for a linear map
  `f` between two modules with bases `b` and `b'`.
* `Module.Basis.det_equiv_comp`: carrying a family along the linear equivalence `b.equiv b'` that
  sends a basis `b` to a basis `b'` with the same index type preserves its determinant.
* `Module.Basis.prod_det_sumElim`: the determinant in a product basis of a family split between
  the two factors is the product of the two determinants.
* `Module.Basis.exists_prod_det_eq_sign_smul_mul`: the same up to sign for a family with exactly
  as many members in the first factor as the rank of the first factor.
* `Module.Basis.det_reindex_self`, `Module.Basis.reindex_det_self`: a basis and its reordering by
  a permutation `σ` have determinants the sign of `σ` in each other.
* `Module.Basis.det_unique`: over an index type with a single element, the determinant of a
  family in a basis `b` is the coordinate in `b` of its single vector.
* `Module.Basis.det_unique_smul`: over an index type with a single element, the single vector of
  a family is its determinant in a basis `b` times the single vector of `b`.
* `Module.Basis.det_smul_smul_vecCons`: rescaling the first two of three vectors by `r` and `r'`
  multiplies their determinant by `r * r'`.
* `Module.Basis.det_equivFun_symm_trans_equivFun`: the coordinate change from a basis `b` to a
  basis `b'` has determinant `b'.det b`.
* `Module.Basis.det_map_eq_det_toMatrix`: evaluating `b'.det` on the image `b.map e` of a basis `b`
  under a linear equivalence `e` gives the determinant of `LinearMap.toMatrix b b' e`.
* `Module.Basis.det_mem_nonZeroDivisors`: the determinant `b.det v` of a linearly independent
  family `v` is a non-zero-divisor.
* `Module.Basis.det_eq_det_of_det_eq_one`: a basis `b'` with `b.det b' = 1` has the same
  determinant form as `b`.
* `Module.Basis.eq_zero_of_forall_det_eq_zero`: the determinant form of a rank-two basis is
  nondegenerate.
* `LinearMap.det_smul_mem_range`: Cramer's rule, `det φ • x ∈ range φ`.
* `LinearMap.injective_of_det_mem_nonZeroDivisors`: an endomorphism of a free module of finite
  rank whose determinant is a non-zero-divisor is injective.
* `LinearMap.apply_eq_det_smul_of_finrank_eq_one`: on a free module of rank one, an endomorphism
  is multiplication by its determinant.
* `LinearMap.det_conj'`: the conjugate `e.conj f` by a linear equivalence has the determinant of
  `f`.
* `LinearMap.det_eq_of_comp_eq`: endomorphisms intertwined by a linear equivalence have the same
  determinant.

## Implementation notes

The forms are valued in an arbitrary module `N`, not in `R`. Mathlib's
`AlternatingMap.eq_smul_basis_det` is the `N = R` case of the first result here; the codomain plays
no part in the argument, only the coordinates do, so the `N`-valued statement is what is proved.

The recovery statements need cancellation hypotheses, not just `ω ≠ 0`, and neither of the two
assumed can be dropped:

* without `IsCancelMulZero R`: over `R = ZMod 4`, with `N = R` (which is torsion-free over
  itself), the form `ω = 2 • b.det` is nonzero and satisfies `ω ∘ id = 3 • ω`, while
  `det id = 1`;
* without `Module.IsTorsionFree R N`: over `R = ℤ`, with `M = ℤ²` and `N = ZMod 2`, the
  determinant form reduced mod `2`, `(x, y) ↦ x₀ y₁ - x₁ y₀`, is nonzero and alternating, and
  `φ = 3 • id` scales it by `9`, that is by `1`, while `det φ = 9`.

`IsCancelMulZero R` and `Module.IsTorsionFree R N` are assumed for these recovery statements, and
for nothing else; together they let a nonzero form, an element of a torsion-free module of
alternating or bilinear maps, cancel from `det φ • ω = d • ω`. A left-separating form needs neither:
a scalar killing it kills a basis vector, so vanishes, and
`LinearMap.det_eq_of_compl₁₂_self_eq_smul_of_separatingLeft` holds over every commutative ring. The
examples above are not left-separating: `2 • b.det` pairs `2 • b 0` to zero, and the reduced
determinant form pairs `2 • e₀` to zero.

None of the transformation laws stated for a basis is a `simp` lemma: the basis is a hypothesis
and does not occur in the conclusion, so `simp` could not infer it.

The bilinear statements use `LinearMap.IsAlt.toAlternatingMap` to read an alternating bilinear form
as an `AlternatingMap` on `Fin 2`.

## Provenance

The four transformation and recovery laws are ported from the AINTLIB `HasseWeil` project
(Apache-2.0), revision `513e83879e2f`, file `HasseWeil/WeilPairing/PairingDet.lean`, declarations
`alternating_comp_eq_det_smul` and `det_eq_of_alternating_scaling`. The source states them over a
field, for a scalar-valued form, evaluated at a basis, and proves the first by expanding `φ (b j)`
in coordinates; none of that is reproduced here. `Matrix.detRowAlternating_mulVec` predates
that port and is not from the source, nor is the left-separating recovery statement.
-/

public section

open Module

namespace AlternatingMap

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

end AlternatingMap

namespace Module.Basis

variable {ι ι' R M M' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- Over an index type with a single element, the determinant of a family `v` in a basis `b` is
the coordinate in `b` of its single vector. This is `Matrix.det_unique` for `Module.Basis.det`. -/
theorem det_unique [Unique ι] (b : Basis ι R M) (v : ι → M) :
    b.det v = b.repr (v default) default := by
  rw [det_apply, Matrix.det_unique, toMatrix_apply]

/-- Over an index type with a single element, the single vector of a family `v` is its
determinant in a basis `b` times the single vector of `b`. -/
theorem det_unique_smul [Unique ι] (b : Basis ι R M) (v : ι → M) :
    b.det v • b default = v default := by
  rw [det_unique]
  simpa using b.sum_repr (v default)

end Module.Basis

namespace LinearMap

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

end LinearMap

namespace LinearEquiv

end LinearEquiv

namespace Module.End

end Module.End

namespace Matrix

end Matrix

namespace TauCeti

end TauCeti

namespace Matrix

end Matrix
