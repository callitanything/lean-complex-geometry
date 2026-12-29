/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/Spectrum.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Algebra.StrictPositivity
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Monotone.Monovary
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Spectral decompositions of self-adjoint operators

Mathlib's spectral theorem for a compact self-adjoint operator `T` on a Hilbert space `E` says
that the eigenspaces of `T` have trivial mutual orthogonal complement
(`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`) and that the eigenspaces at
nonzero eigenvalues are finite dimensional
(`ContinuousLinearMap.finite_dimensional_eigenspace`).  This file turns the first statement into
the form the applications want: **`E` has an orthonormal basis consisting of eigenvectors of
`T`**.

The construction is the classical one.  Each eigenspace is closed, hence a Hilbert space in its
own right, so it has a Hilbert basis; the eigenspaces are mutually orthogonal, so the union of
those bases is an orthonormal family; and a vector orthogonal to the whole family is orthogonal
to every eigenspace, hence zero.  `HilbertBasis.mkOfOrthogonalEqBot` then assembles the family
into a Hilbert basis of `E`.

In finite dimensions, this file also packages Mathlib's ordered eigenbasis into the spans of
any chosen set of its eigenvectors. In particular, the negative and positive spectral subspaces,
spanned by the eigenvectors with negative and with positive eigenvalue, are disjoint, invariant
under the operator, and together span the whole space when the operator is injective; the
quadratic form `re ⟪T v, v⟫` is coercive on the positive one and anticoercive on the negative one,
with constant any lower bound for the absolute values of the nonzero eigenvalues. Writing
the determinant as the product of the eigenvalues shows that a positive operator has nonnegative
determinant, and its smallest eigenvalue, the infimum of the Rayleigh quotient, bounds an injective
positive operator below. If an invertible operator anticommutes with the symmetric operator, as a
complex structure anticommutes with the shape operator of a complex submanifold, then the ordered
eigenvalues are antisymmetric, so the positive and negative spectral subspaces have equal
dimension.

No separability is assumed anywhere: the basis is indexed by a set of vectors of `E`, exactly as
in Mathlib's `exists_hilbertBasis`, and the eigenvalue `0` may well carry an infinite-dimensional
eigenspace.  When `T` is injective that eigenspace is trivial and every basis vector has a
nonzero eigenvalue, which is the form the eigenvalue problem of an elliptic operator uses.

## Main declarations

* `ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_of_dense_eigenspaces`:
  an operator whose eigenspaces are mutually orthogonal with dense span admits a Hilbert basis of
  eigenvectors.
* `ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector`: the compact symmetric
  specialization of the preceding result.
* `ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero`: for an injective compact
  symmetric operator, every vector of that basis has a nonzero eigenvalue.
* `ContinuousLinearMap.exists_hilbertBasis_apply_eq_smul_of_isCompactOperator`: an operator
  `B : W → H` with a right inverse that is compact and symmetric into `H` has a Hilbert basis of
  `H` of eigenvectors, with eigenvalues bounded away from `0`.
* `ContinuousLinearMap.hasSum_smul_repr_of_apply_eq_smul`: an operator diagonal in a Hilbert
  basis is the sum of its eigencomponents, the spectral expansion such a basis is for.
* `LinearMap.IsSymmetric.inner_sub_apply_of_apply_eq_smul_of_apply_eq_smul`: the cross term of
  the difference of two operators on eigenvectors is the eigenvalue difference times their inner
  product.
* `LinearMap.IsSymmetric.eigenvectorSpan`: the span of the eigenvectors of the ordered
  eigenbasis whose indices lie in a specified set.
* `LinearMap.IsSymmetric.negativeSpectralSubspace` and
  `LinearMap.IsSymmetric.positiveSpectralSubspace`: the negative and positive halves of the
  finite-dimensional spectral splitting.
* `LinearMap.IsSymmetric.mul_norm_sq_le_re_inner_of_mem_positiveSpectralSubspace` and
  `LinearMap.IsSymmetric.re_inner_le_neg_mul_norm_sq_of_mem_negativeSpectralSubspace`: the
  quadratic form is coercive on the positive spectral subspace and anticoercive on the negative
  one, with the constant of `LinearMap.IsSymmetric.exists_pos_forall_le_abs_eigenvalues`.
* `LinearMap.IsSymmetric.card_filter_eigenvalues_eq_zero`: the number of vanishing ordered
  eigenvalues is the nullity.
* `LinearMap.IsSymmetric.eigenvalues_rev_of_anticommute`: if an invertible operator anticommutes
  with `T`, the `i`-th largest eigenvalue of `T` is minus its `i`-th smallest.
* `finrank_positiveSpectralSubspace_eq_finrank_negativeSpectralSubspace_of_anticommute`, in the
  same namespace: in that case the positive and negative spectral subspaces have the same
  dimension.
* `LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis`: an antitone list of eigenvalues on a basis
  of eigenvectors, orthonormal or not, is the sorted eigenvalue list.
* `LinearMap.IsSymmetric.eigenvalues_neg`: the ordered eigenvalues of `-T` are the negated
  eigenvalues of `T` in reverse order.
* `LinearMap.IsPositive.det_nonneg`: a positive operator on a finite-dimensional space has
  nonnegative determinant, the product of its eigenvalues.
* `LinearMap.IsPositive.abs_det_neg`: on a real space, `|det (-S)| = det S` for positive `S`.
* `LinearMap.IsPositive.det_pos`: an injective positive operator on a finite-dimensional space has
  positive determinant.
* `IsStrictlyPositive.det_pos`: a strictly positive continuous linear operator on a
  finite-dimensional inner product space has positive determinant.
* `LinearMap.IsPositive.exists_pos_mul_norm_sq_le_re_inner`: an injective positive operator on a
  finite-dimensional space is coercive.
* `ContinuousLinearMap.IsPositive.det_one_sub_smul_id_add_smul_pos`: interpolating the identity
  with a positive operator `A` as `(1 - t) • 1 + t • A`, `0 ≤ t < 1`, gives positive determinant.

## References

H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
Theorem 6.11 (the Hilbert--Schmidt spectral decomposition); L. C. Evans, *Partial Differential
Equations*, Appendix D.6.

The eigenvector cross-term identity
`LinearMap.IsSymmetric.inner_sub_apply_of_apply_eq_smul_of_apply_eq_smul` is adapted from the
corresponding eigenvector identity of the
[AIQ-Kitware DKPS formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization)
(Kitware, Inc.; Apache-2.0), generalized here to `RCLike` scalars and a non-symmetric second
operator.
-/

public section

open Module.End
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

namespace ContinuousLinearMap

variable [CompleteSpace E] {T : E →L[𝕜] E}

end ContinuousLinearMap

namespace LinearMap.IsSymmetric

/-! ### Eigenvector identities -/

variable {n : ℕ} [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}

/-! ### Finite-dimensional eigenvector spans -/

/-- An injective symmetric operator has no zero eigenvalue in its ordered eigenvalue family. -/
theorem eigenvalues_ne_zero_of_ker_eq_bot (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (hker : LinearMap.ker T = ⊥) (i : Fin n) :
    hT.eigenvalues hn i ≠ 0 := by
  intro hi
  have hev := hT.hasEigenvalue_eigenvalues hn i
  rw [hi, RCLike.ofReal_zero, Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero,
    hker] at hev
  exact hev rfl

/-! ### The quadratic form on the spectral subspaces -/

/-! ### Operators anticommuting with an invertible operator -/

/-! ### Sorted-eigenvalue uniqueness -/

/-! ### Eigenvalues of the negation -/

/-! ### Eigenvalues of intertwined operators -/

/-! ### Determinant of an affine function of the operator -/

end LinearMap.IsSymmetric

namespace LinearMap.IsPositive

open scoped ComplexOrder

variable [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}

end LinearMap.IsPositive

namespace IsStrictlyPositive

open scoped ComplexOrder

end IsStrictlyPositive

namespace ContinuousLinearMap.IsPositive

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

end ContinuousLinearMap.IsPositive
