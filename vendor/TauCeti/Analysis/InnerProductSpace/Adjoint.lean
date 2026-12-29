/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, Claude Opus 5
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/Adjoint.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Affine.MazurUlam
import TauCeti.Analysis.Normed.Operator.ClosedRange
public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Adjoints of linear maps

An endomorphism and its adjoint have the same real quadratic form
(`ContinuousLinearMap.re_inner_star_apply_self`).
For bounded operators between complete inner product spaces, the adjoint takes values in the
orthogonal complement of the kernel (`ContinuousLinearMap.adjoint_apply_mem_orthogonal_ker`)
while the operator takes values in the orthogonal complement of the kernel of its adjoint
(`ContinuousLinearMap.apply_mem_orthogonal_ker_adjoint`),
and the adjoint is injective exactly when the operator has dense range
(`ContinuousLinearMap.adjoint_injective_iff_denseRange`).
The Gram operator of an operator with finite-dimensional source is invertible exactly when the
operator is injective (`ContinuousLinearMap.isUnit_adjoint_comp_self_iff`).
An operator on a Hilbert space is invertible exactly when its adjoint is
(`ContinuousLinearMap.isUnit_adjoint_iff`), and inversion commutes with the adjoint
(`ContinuousLinearMap.ringInverse_adjoint`). Likewise an operator between two Hilbert spaces is
invertible (`ContinuousLinearMap.isInvertible_adjoint_iff`) or of finite rank
(`ContinuousLinearMap.hasFiniteRange_adjoint_iff`) exactly when its adjoint is.
An operator on a Hilbert space that is bounded below by `M⁻¹` and has injective adjoint is
invertible with `‖T⁻¹‖ ≤ M`
(`ContinuousLinearMap.isUnit_and_norm_ringInverse_le_of_forall_norm_le`); in particular a scalar
at which a normal operator is bounded below is not in its spectrum
(`IsStarNormal.notMem_spectrum_of_forall_mul_norm_le`). Consequently a normal operator with
closed range, such as a self-adjoint Fredholm operator, has a gap in its spectrum around `0`: it is
bounded below on the orthogonal complement of its kernel, so some ball around `0` meets its
spectrum at most in `0`
(`IsStarNormal.exists_pos_spectrum_inter_ball_subset_of_isClosed_range`). If an operator between
Hilbert spaces satisfies `‖x‖ ≤ M ‖T x‖`, every vector `y` is `T† z` with `‖z‖ ≤ M ‖y‖`
(`ContinuousLinearMap.exists_adjoint_apply_eq_and_norm_le`).
On real Hilbert spaces the Riesz isomorphisms carry the adjoint to the transpose
`ContinuousLinearMap.precomp` on continuous duals (`ContinuousLinearMap.precomp_comp_toDual`).
For a continuous linear equivalence between complete inner product spaces, the adjoint is
bijective (`ContinuousLinearEquiv.adjoint_bijective`).
Its adjoint gives an equivalence in the reverse direction (`ContinuousLinearEquiv.adjointEquiv`),
with the adjoint of the inverse as inverse; the adjoint of a dilation by `c` is the dilation
by the conjugate of `c` (`ContinuousLinearEquiv.adjointEquiv_apply_of_eq_smul`). For a family of
equivalences continuous in the operator norm, the adjoints are again continuous
(`ContinuousLinearEquiv.continuous_adjointEquiv`).
For a finite-dimensional linear isometry, the adjoint returns its image vectors to their
preimages (`LinearIsometry.adjoint_apply_apply`); for an isometry of a space to itself it is also
a right inverse (`LinearIsometry.apply_adjoint_apply`). The adjoint of any linear isometry is a
contraction (`LinearIsometry.norm_adjoint_toContinuousLinearMap_le`). The inverse of a unitary
operator undoes it on vectors (`Unitary.inv_apply_apply`, `Unitary.apply_inv_apply`), so it
carries the images `g eᵢ` of a family back to `eᵢ` (`Unitary.inv_apply_eq_of_forall_apply_eq`),
and conjugation by a unitary operator transports inner products
(`Unitary.inner_inv_mul_mul_apply`).
If unitary operators `S₀`, `S₁` carry `A` to `A'`, `A' ∘ S₀ = S₁ ∘ A`, they carry the adjoints
in the reverse direction, `A'† ∘ S₁ = S₀ ∘ A†`
(`ContinuousLinearMap.adjoint_comp_eq_comp_adjoint_of_mem_unitary`).

An isometric inclusion also identifies the operator algebra of its source isometrically with
an orthogonal corner in the target's operator algebra: extend by zero using `e T e†`.
Compression is its inverse on this corner, and extension preserves composition and adjoints.

## Main definitions

* `ContinuousLinearMap.compression A X`: the compression `X† A X` of `A` along `X`.
* `LinearIsometry.cornerEmbedding`: extension by zero `T ↦ e T e†`, an isometric embedding
  of operator spaces along an isometric inclusion; `LinearIsometry.cornerNonUnitalStarAlgHom` is
  the same map bundled as a non-unital star homomorphism.
* `ContinuousLinearEquiv.adjointEquiv`: the adjoint as a continuous linear equivalence, with the
  same operator norm (`ContinuousLinearEquiv.norm_adjointEquiv`), bounded below by `‖A⁻¹‖⁻¹`
  (`ContinuousLinearEquiv.norm_le_norm_symm_mul_norm_adjointEquiv`).
* `ContinuousLinearMap.adjointRealLinearIsometryEquiv`: the adjoint `T ↦ T†` of operators between
  real or complex Hilbert spaces as a real-linear isometric equivalence, inverse to the one in the
  reverse direction (`ContinuousLinearMap.adjointRealLinearIsometryEquiv_symm`), and
  `ContinuousLinearMap.adjointRealCLM`, its underlying real-linear continuous map.
* `ContDiff.clm_adjoint`: the pointwise adjoint of a `C^n` family of operators is `C^n`; for a
  continuous family it is continuous (`Continuous.clm_adjoint`). Its derivative is the adjoint of
  the derivative (`HasFDerivAt.clm_adjoint`, `fderiv_clm_adjoint`).
* `ContinuousLinearMap.adjointCompL`, `ContinuousLinearMap.compAdjointL`: the real-bilinear
  continuous maps `(S, T) ↦ S† ∘ T` and `(T, S) ↦ S ∘ T†`; sandwiched compositions obey
  `‖P† ∘ T ∘ Q‖ ≤ ‖P‖ * ‖T‖ * ‖Q‖` (`ContinuousLinearMap.norm_adjoint_comp_comp_le`).
* `ContinuousLinearMap.finiteRankOperators`: the nonunital star subalgebra of finite-rank
  bounded operators on a Hilbert space.

The adjoint commutes with real scalars whenever these act on operators through `𝕜`
(`ContinuousLinearMap.starModule_real`).
A continuous endomorphism of a real Hilbert space lies in the Lie algebra
`so(V) = skewAdjointLieSubalgebra (innerₗ V)` exactly when it is skew-adjoint, `A† = -A`
(`ContinuousLinearMap.coe_mem_skewAdjointLieSubalgebra_innerₗ_iff`); in finite dimension this
coercion is a Lie algebra isomorphism from the skew-adjoint elements of `V →L[ℝ] V` onto `so(V)`
(`ContinuousLinearMap.skewAdjointLieSubalgebraInnerₗEquiv`).

## Further results

Two families of adjoints of linear maps between finite-dimensional inner product spaces:

* the adjoint of an isometric isomorphism `e : E ≃ₗᵢ[𝕜] F`, viewed as a linear map, is its
  inverse (`LinearIsometryEquiv.adjoint_coe_eq_symm`). This is Mathlib's
  `LinearIsometryEquiv.adjoint_toLinearMap_eq_symm`, stated for the coercion
  `(e : E →ₗ[𝕜] F)` in which compositions with isometric isomorphisms are usually written;
* on the `L²` product `WithLp 2 (E × F)`, the coordinate projections `WithLp.fstₗ` and
  `WithLp.sndₗ` are adjoint to the inclusions `x ↦ (x, 0)` and `y ↦ (0, y)` of the two factors.

Finally, a pointwise bound `‖C x‖ ≤ c * ‖x‖` passes to the adjoint
(`LinearMap.norm_adjoint_apply_le`). This is the operator-norm bound `‖C†‖ ≤ ‖C‖` in pointwise
form for algebraic linear maps, deduced from Mathlib's isometry `ContinuousLinearMap.adjoint`;
for bounded operators, an extended operator-norm bound `‖T‖ₑ ≤ M` gives `‖T† v‖ ≤ M * ‖v‖`
(`ContinuousLinearMap.norm_adjoint_apply_le_of_enorm_le`).
Similarly, if `‖e⁻¹ x‖ ≤ ‖x‖ / √λ`, then `‖M‖ ≤ λ⁻¹ ‖e† ∘ M ∘ e‖`
(`ContinuousLinearEquiv.norm_le_inv_mul_norm_adjoint_comp_comp`).
If a linear map vanishes on `Tᗮ`, its adjoint takes values in `T`
(`LinearMap.adjoint_apply_mem_of_forall_mem_orthogonal`). The determinant of the adjoint of an
endomorphism is the conjugate of its determinant (`LinearMap.det_adjoint`), and likewise for
continuous endomorphisms (`ContinuousLinearMap.det_adjoint`) and for the adjoint equivalence
(`ContinuousLinearEquiv.det_adjointEquiv`), so the determinants of an invertible real operator
and of the adjoint of its inverse multiply to `1`
(`ContinuousLinearMap.det_mul_det_adjoint_ringInverse`). For a surjective
linear map, the orthogonal complement of its kernel has the dimension of the codomain
(`LinearMap.finrank_orthogonal_ker_of_surjective`).

The range of the adjoint consists of coefficients of functionals represented by an inner
product against the image (`LinearMap.mem_range_adjoint_iff_exists_inner_apply_eq`).
For a specified representing vector, its adjoint image is the coefficient of the functional
(`LinearMap.forall_inner_apply_eq_iff_eq_adjoint_apply`).
The adjoint is surjective exactly when the original map is injective
(`LinearMap.surjective_adjoint_iff_injective`).

Passing a finite-dimensional operator to continuous linear maps and back preserves its adjoint
(`LinearMap.toContinuousLinearMap_star`, `ContinuousLinearMap.toLinearMap_star`) and the first
passage preserves its normality
(the instance `LinearMap.isStarNormal_toContinuousLinearMap`).

For a family of bounded operators,
`ContinuousLinearMap.orthogonal_iInf_ker_eq_closure_iSup_range_adjoint` identifies
the orthogonal complement of the joint kernel with the closure of the sum of the adjoint ranges,
by Mathlib's adjoint and orthogonal complement identities.
`LinearMap.orthogonal_iInf_ker_eq_iSup_range_of_isStarNormal` gives the sum of the original ranges
for finite-dimensional normal operators. The linear-map commuting-square range lemmas then give
transport into the target complement (`LinearMap.orthogonal_iInf_ker_le_comap_of_isStarNormal`)
and onto it for surjective intertwiners (`LinearMap.map_orthogonal_iInf_ker_eq_of_isStarNormal`).

For an endomorphism `T` of a finite-dimensional space, `T - T†` is skew-symmetric
(`LinearMap.inner_sub_adjoint_apply`).
The symmetric part `(A + A†) / 2` of an operator `A` on a Hilbert space is symmetric
(`ContinuousLinearMap.isSymmetric_two_inv_smul_add_adjoint`) and has the real quadratic form of
`A` (`ContinuousLinearMap.re_inner_two_inv_smul_add_adjoint_apply`).

Unitary operators on a Hilbert space act by isometries (`Unitary.instIsIsometricSMul`), and
conjugation by an isometric isomorphism of Hilbert spaces commutes with adjoints
(`LinearIsometryEquiv.adjoint_conjContinuousAlgEquiv`). The adjoint of the inverse of such an
isomorphism is the isomorphism itself (`LinearIsometryEquiv.adjoint_toContinuousLinearEquiv_symm`).

-/

public section

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace ContinuousLinearMap

open scoped InnerProduct InnerProductSpace

section Inverse

variable [CompleteSpace E]

/-- The adjoint of an operator on a Hilbert space is invertible exactly when the operator is. -/
@[simp]
theorem isUnit_adjoint_iff {A : E →L[𝕜] E} : IsUnit (adjoint A) ↔ IsUnit A := by
  simpa only [star_eq_adjoint] using isUnit_star (a := A)

end Inverse

section RealDual

open InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

end RealDual

section RealAdjoint

variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V] [NormedAddCommGroup W]
  [InnerProductSpace 𝕜 W] [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W] [CompleteSpace W]

/-- The Hilbert space adjoint `T ↦ T†`, as a real-linear isometric equivalence: the
conjugate-linear isometry `ContinuousLinearMap.adjoint` is real-linear by the Mazur-Ulam
theorem. -/
noncomputable def adjointRealLinearIsometryEquiv : (V →L[𝕜] W) ≃ₗᵢ[ℝ] (W →L[𝕜] V) :=
  IsometryEquiv.toRealLinearIsometryEquivOfMapZero
    (adjoint (𝕜 := 𝕜) (E := V) (F := W)).toIsometryEquiv (by simp)

@[simp]
theorem adjointRealLinearIsometryEquiv_apply (T : V →L[𝕜] W) :
    adjointRealLinearIsometryEquiv T = adjoint T := by
  rw [adjointRealLinearIsometryEquiv, IsometryEquiv.coe_toRealLinearIsometryEquivOfMapZero,
    LinearIsometryEquiv.coe_toIsometryEquiv]

/-- The Hilbert space adjoint `T ↦ T†`, as a real-linear continuous map: the underlying map of
`ContinuousLinearMap.adjointRealLinearIsometryEquiv`. -/
noncomputable def adjointRealCLM : (V →L[𝕜] W) →L[ℝ] (W →L[𝕜] V) :=
  (adjointRealLinearIsometryEquiv (𝕜 := 𝕜) (V := V) (W := W)).toContinuousLinearEquiv

@[simp]
theorem adjointRealCLM_apply (T : V →L[𝕜] W) : adjointRealCLM T = adjoint T := by
  rw [adjointRealCLM, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, adjointRealLinearIsometryEquiv_apply]

/-- The real-bilinear map `(S, T) ↦ S† ∘ T` on operators between Hilbert spaces. -/
noncomputable def adjointCompL : (V →L[𝕜] W) →L[ℝ] (V →L[𝕜] W) →L[ℝ] (V →L[𝕜] V) :=
  (bilinearRestrictScalars ℝ ℝ (compL 𝕜 V W V)).comp adjointRealCLM

@[simp]
theorem adjointCompL_apply (S T : V →L[𝕜] W) : adjointCompL S T = adjoint S ∘L T := by
  simp [adjointCompL]

theorem norm_adjointCompL_apply_le (S T : V →L[𝕜] W) : ‖adjointCompL S T‖ ≤ ‖S‖ * ‖T‖ := by
  rw [adjointCompL_apply, ← LinearIsometryEquiv.norm_map adjoint S]
  exact opNorm_comp_le _ _

/-- The real-bilinear map `(T, S) ↦ S ∘ T†` on operators between Hilbert spaces. -/
noncomputable def compAdjointL : (V →L[𝕜] W) →L[ℝ] (V →L[𝕜] W) →L[ℝ] (W →L[𝕜] W) :=
  (bilinearRestrictScalars ℝ ℝ (compL 𝕜 W V W)).flip.comp adjointRealCLM

@[simp]
theorem compAdjointL_apply (T S : V →L[𝕜] W) : compAdjointL T S = S ∘L adjoint T := by
  simp [compAdjointL]

theorem norm_compAdjointL_apply_le (T S : V →L[𝕜] W) : ‖compAdjointL T S‖ ≤ ‖T‖ * ‖S‖ := by
  rw [compAdjointL_apply, mul_comm, ← LinearIsometryEquiv.norm_map adjoint T]
  exact opNorm_comp_le _ _

end RealAdjoint

section SkewAdjointLieSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {V}

end SkewAdjointLieSubalgebra

end ContinuousLinearMap

/-! ### The spectral gap at `0` -/

section SpectralGap

open Set

variable [CompleteSpace E] {T : E →L[𝕜] E}

namespace IsStarNormal

end IsStarNormal

end SpectralGap

namespace ContinuousLinearEquiv

open scoped InnerProduct

/-- The adjoint of `A⁻¹` is a left inverse of the adjoint of `A`. -/
@[simp]
theorem adjoint_symm_adjoint_apply [CompleteSpace E] [CompleteSpace F]
    (A : E ≃L[𝕜] F) (x : F) :
    ContinuousLinearMap.adjoint (A.symm : F →L[𝕜] E)
      (ContinuousLinearMap.adjoint (A : E →L[𝕜] F) x) = x := by
  simp [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_id]

/-- The adjoint of a continuous linear equivalence `A`, as an equivalence whose inverse is the
adjoint of `A⁻¹`. -/
noncomputable def adjointEquiv [CompleteSpace E] [CompleteSpace F]
    (A : E ≃L[𝕜] F) : F ≃L[𝕜] E :=
  ofContinuousLinearMap (ContinuousLinearMap.adjoint (A : E →L[𝕜] F))
    (ContinuousLinearMap.adjoint (A.symm : F →L[𝕜] E))
    (ContinuousLinearMap.ext (adjoint_symm_adjoint_apply A.symm))
    (ContinuousLinearMap.ext (adjoint_symm_adjoint_apply A))

/-- Applying the adjoint equivalence is applying the adjoint map. -/
@[simp]
theorem adjointEquiv_apply [CompleteSpace E] [CompleteSpace F]
    (A : E ≃L[𝕜] F) (x : F) :
    A.adjointEquiv x = ContinuousLinearMap.adjoint (A : E →L[𝕜] F) x := by
  rfl

end ContinuousLinearEquiv

namespace ContinuousLinearMap

variable [CompleteSpace E] [CompleteSpace F]

end ContinuousLinearMap

/-! ### Operator corners -/

noncomputable section OperatorCorners

namespace LinearIsometry

open ContinuousLinearMap

variable [CompleteSpace E] [CompleteSpace F]

end LinearIsometry

end OperatorCorners

namespace Unitary

end Unitary

namespace LinearIsometryEquiv

end LinearIsometryEquiv

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

namespace LinearIsometry

end LinearIsometry

namespace LinearIsometryEquiv

end LinearIsometryEquiv

namespace WithLp

end WithLp

namespace LinearMap

/-- The determinant of the adjoint of an endomorphism is the conjugate of its determinant. -/
@[simp]
theorem det_adjoint (f : E →ₗ[𝕜] E) : (adjoint f).det = star f.det := by
  let b := stdOrthonormalBasis 𝕜 E
  rw [← det_toMatrix b.toBasis, ← det_toMatrix b.toBasis, toMatrix_adjoint b b,
    Matrix.det_conjTranspose]

omit [FiniteDimensional 𝕜 E] in
/-- The determinant of the adjoint of a continuous endomorphism is the conjugate of its
determinant. If `E` is infinite-dimensional, both determinants are `1` by convention. -/
@[simp]
theorem _root_.ContinuousLinearMap.det_adjoint [CompleteSpace E] (A : E →L[𝕜] E) :
    (ContinuousLinearMap.adjoint A).det = star A.det := by
  -- In infinite dimensions both determinants are `1`.
  by_cases hE : FiniteDimensional 𝕜 E
  · rw [ContinuousLinearMap.det, ContinuousLinearMap.det,
      ← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.det_adjoint]
  · simp [ContinuousLinearMap.det, det_eq_one_of_not_module_finite hE]

end LinearMap

section NormalKernels

open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 𝕝 E F ι : Type*} [RCLike 𝕜] [RCLike 𝕝]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕝 F] [FiniteDimensional 𝕝 F]
  {σ : 𝕜 →+* 𝕝}
  (f : E →ₛₗ[σ] F) {A : ι → E →ₗ[𝕜] E} {B : ι → F →ₗ[𝕝] F}

end LinearMap

end NormalKernels

namespace ContinuousLinearEquiv

end ContinuousLinearEquiv

namespace ContinuousLinearMap

/-- The determinants of an invertible operator on a finite-dimensional real inner product space and
of the adjoint of its inverse multiply to `1`. -/
theorem det_mul_det_adjoint_ringInverse {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (hA : IsUnit A) :
    A.det * (adjoint (Ring.inverse A)).det = 1 := by
  rw [det_adjoint, star_trivial, det, det, ← LinearMap.det_comp, ← toLinearMap_comp, ← mul_def,
    Ring.mul_inverse_cancel A hA, toLinearMap_one, map_one]

end ContinuousLinearMap
