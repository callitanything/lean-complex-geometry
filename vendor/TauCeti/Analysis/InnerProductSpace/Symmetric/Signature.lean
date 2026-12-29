/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/Symmetric/Signature.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Topology.Algebra.Module.BilinearForm
public import Mathlib.Analysis.InnerProductSpace.Semisimple
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.Normed.Algebra.SquareRoot
public import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# The signature of the quadratic form of a symmetric operator

Let `T` be a symmetric operator on a finite-dimensional real inner product space `E`, and `Q` the
quadratic form `x ↦ ⟪T x, x⟫`. In an orthonormal eigenbasis of `T`, the form `Q` is the weighted
sum of squares whose weights are the eigenvalues of `T`. By Sylvester's law of inertia, the
negative index `sigNeg Q` of `Q` is therefore the number of negative eigenvalues of `T`, counted
with multiplicity, which is the dimension of the point-spectral subspace of `T` for `(-∞, 0)`;
likewise the positive index `sigPos Q` is the dimension of the point-spectral subspace for
`(0, ∞)`.

This identifies the two descriptions of a Morse index used side by side in the theory of the
trajectory operator `d/ds + A(s)`: as the negative index of a symmetric bilinear form, the form in
which crossing forms and their signatures are stated, and as the number of negative eigenvalues of
a symmetric operator, the form in which the Fredholm index is computed.

The form `Q` is passed together with the identity `Q x = ⟪T x, x⟫`, so the results apply to any
presentation of it, such as a Hessian quadratic form or the diagonal of a continuous bilinear form.

## Main results

In the namespace `LinearMap.IsSymmetric`:

* `equivalent_weightedSumSquares_eigenvalues`: `Q` is equivalent to the weighted sum of squares
  with the eigenvalues of `T` as weights.
* `sigNeg_eq_ncard_eigenvalues_neg`, `sigPos_eq_ncard_eigenvalues_pos`: the negative and positive
  indices of `Q` count the negative and positive eigenvalues of `T`.
* `sigNeg_eq_finrank_pointSpectralSubspace`: the negative index of `Q` is the dimension of the
  negative point-spectral subspace of `T`.
* `sigPos_eq_finrank_pointSpectralSubspace`: the positive index of `Q` is the dimension of the
  positive point-spectral subspace of `T`.
* `sign_det_eq_neg_one_pow_sigNeg`: when `T` is injective, the sign of its determinant is
  `(-1) ^ sigNeg Q`, since the determinant is the product of the eigenvalues.
* `isSymm_toBilinForm_innerSL_comp`, `sigNeg_toBilinForm_innerSL_comp`,
  `sigPos_toBilinForm_innerSL_comp`: the continuous bilinear form `⟪T ·, ·⟫` is symmetric, and its
  negative and positive indices count the negative and positive eigenvalues of `T`.

In the namespace `ContinuousLinearMap`:

* `nondegenerate_toBilinForm_innerSL_comp_iff`: the form `⟪T ·, ·⟫` of an operator `T` is
  nondegenerate exactly when `T` is injective.
* `ker_innerSL_comp`: the kernel of the form `⟪T ·, ·⟫` is the kernel of `T`.

In the namespace `TauCeti`, for families of symmetric operators:

* `eventually_ker_eq_bot_and_sigNeg_eq_of_tendsto`: along a family tending to an injective limit
  `L`, the operators are eventually injective, and the negative index of their forms is eventually
  the number of negative eigenvalues of `L`.
* `exists_le_forall_ker_eq_bot_and_sigNeg_eq_of_tendsto`: a family on `ℝ` with injective limits at
  `±∞` is injective outside a compact interval `[a, b]`, and the negative indices of its forms at
  `a` and `b` count the negative eigenvalues of the limits.
-/

public section

open Set Filter
open scoped InnerProductSpace Topology

namespace LinearMap.IsSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : E →ₗ[ℝ] E} {Q : QuadraticForm ℝ E}

/-- The quadratic form `x ↦ ⟪T x, x⟫` of a symmetric operator `T` is equivalent to the weighted
sum of squares whose weights are the eigenvalues of `T`: an orthonormal eigenbasis diagonalizes
it. -/
theorem equivalent_weightedSumSquares_eigenvalues (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank ℝ E = n) (hQ : ∀ x, Q x = ⟪T x, x⟫_ℝ) :
    QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares ℝ (hT.eigenvalues hn)) := by
  subst hn
  let b := hT.eigenvectorBasis rfl
  -- The polar form of `Q` is `⟪T x, y⟫`, because `T` is symmetric.
  have hassoc (x y : E) : QuadraticMap.associated Q x y = ⟪T x, y⟫_ℝ := by
    rw [QuadraticMap.associated_apply, Module.End.smul_def,
      QuadraticMap.half_moduleEnd_apply_eq_half_smul]
    simp [invOf_eq_inv, hQ, inner_add_left, inner_add_right, hT y x, real_inner_comm]
    ring
  have hb (i : Fin (Module.finrank ℝ E)) : T (b i) = hT.eigenvalues rfl i • b i :=
    hT.apply_eigenvectorBasis rfl i
  have horth : (QuadraticMap.associated Q).IsOrthoᵢ b := by
    rw [LinearMap.isOrthoᵢ_def]
    intro i j hij
    rw [hassoc, hb, real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal i j]
    simp [hij]
  have hweights : (fun i ↦ Q (b i)) = hT.eigenvalues rfl := by
    funext i
    rw [hQ, hb, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
      mul_one]
  rw [← hweights]
  exact ⟨QuadraticForm.isometryEquivWeightedSumSquares Q b.toBasis horth⟩

/-- The negative index of the quadratic form `x ↦ ⟪T x, x⟫` of a symmetric operator `T` is the
number of negative eigenvalues of `T`, counted with multiplicity. -/
theorem sigNeg_eq_ncard_eigenvalues_neg (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank ℝ E = n) (hQ : ∀ x, Q x = ⟪T x, x⟫_ℝ) :
    sigNeg Q = {i | hT.eigenvalues hn i < 0}.ncard :=
  QuadraticForm.sigNeg_of_equiv_weightedSumSquares
    (hT.equivalent_weightedSumSquares_eigenvalues hn hQ)

/-- **The sign of the determinant of a symmetric operator.** If `T` is an injective symmetric
operator, the sign of its determinant is `(-1)` to the negative index of the quadratic form
`x ↦ ⟪T x, x⟫`: the determinant is the product of the eigenvalues, none of which vanishes, and
exactly `sigNeg Q` of them are negative. -/
theorem sign_det_eq_neg_one_pow_sigNeg (hT : T.IsSymmetric) (hker : LinearMap.ker T = ⊥)
    (hQ : ∀ x, Q x = ⟪T x, x⟫_ℝ) :
    SignType.sign (LinearMap.det T) = (-1) ^ sigNeg Q := by
  classical
  rw [hT.det_eq_prod_eigenvalues rfl, hT.sigNeg_eq_ncard_eigenvalues_neg rfl hQ,
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← signHom_apply, map_prod, Finset.card_filter, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases (hT.eigenvalues_ne_zero_of_ker_eq_bot rfl hker i).lt_or_gt with h | h
  · simp [h, sign_neg h]
  · simp [h.not_gt, sign_pos h]

/-! ### The bilinear form of an operator -/

end LinearMap.IsSymmetric

/-! ### Families of symmetric operators near an injective limit -/

namespace TauCeti

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end TauCeti
