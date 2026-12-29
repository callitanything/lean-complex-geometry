/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Symplectic/Complex/OrthonormalBasis.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.LinearAlgebra.Complex.Determinant
public import Mathlib.Algebra.Order.Star.Projection
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.Ideal
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.ContinuousMap.Star
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.Complex.Orientation
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.Algebra.Module.LinearMap.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# Adapted orthonormal bases of an orthogonal complex structure

An orthogonal almost complex structure `J` on a finite-dimensional real inner product space
of dimension `2 * n` admits an orthonormal basis `(u₁, J u₁, …, uₙ, J uₙ)`. The statement
includes dimension zero. Every such basis is a Darboux basis for the associated symplectic form
`ω(v, w) = ⟪J v, w⟫` (`TauCeti.AlmostComplexStructure.symplecticForm`) and therefore induces the
symplectic orientation `ω.orientation`
(`TauCeti.AlmostComplexStructure.toBasis_orientation_eq_symplecticForm_orientation`).

The construction takes a complex orthonormal basis for the Hermitian metric induced by `J`, whose
coordinates are a real linear isometry with `ℂⁿ` turning `J` into multiplication by `i`, then uses
`TauCeti.complexEuclideanRealLinearIsometryEquiv` to place each real coordinate immediately before
its imaginary coordinate. Both constructions preserve the original norm
and real scalar action.

Conversely, every even-dimensional real inner product space carries an orthogonal almost complex
structure: transport multiplication by `i` along a real linear isometry with `ℂⁿ`. In dimension
four, any unit vector extends to an oriented unitary orthonormal frame for a compatible symplectic
form
(`exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation_of_norm_eq_one`).

In dimension four, an adapted orthonormal basis can also be chosen to depend continuously on the
complex structure. For an orthogonal complex structure `K`, a unit vector `a` and a vector `c`
outside the complex line spanned by `a` and `K a`, the vectors `(a, K a, u, K u)`, with `u` the
normalized component of `c` orthogonal to `a` and `K a`, form an orthonormal basis adapted to `K`.
The orthogonal transformation carrying a fixed basis adapted to `J₀` to it depends continuously on
`K` while `c` stays outside that complex line.

## Main results

* `TauCeti.AlmostComplexStructure.exists_linearIsometryEquiv_euclideanSpace`: an orthogonal almost
  complex structure is multiplication by `i` in a real linear isometry with `ℂⁿ`.
* `TauCeti.SymplecticForm.apply_map_map_eq_im_inner`: in such an isometry, a symplectic form whose
  metric `ω(·, J ·)` is the inner product is the imaginary part of the Hermitian product.
* `TauCeti.AlmostComplexStructure.exists_adapted_orthonormalBasis`: adapted orthonormal bases
  exist in every even dimension `2 * n`.
* `TauCeti.AlmostComplexStructure.exists_orthonormal_forall_inner_apply_eq_zero`: up to half the
  dimension, there are families of `r` vectors orthonormal for the Hermitian metric of `J`.
* `TauCeti.AlmostComplexStructure.exists_forall_norm_apply_eq`: orthogonal almost complex
  structures exist in even dimension.
* `TauCeti.AlmostComplexStructure.toBasis_orientation_eq_symplecticForm_orientation`: every adapted
  orthonormal basis in dimension `2 * n` induces the symplectic orientation of `ω(v, w) = ⟪J v, w⟫`.
* `TauCeti.AlmostComplexStructure.orthonormal_of_norm_eq_one_of_inner_eq_zero`: unit vectors
  `ξ`, `η` with `η` orthogonal to `ξ` and `J ξ` give the orthonormal family `(ξ, J ξ, η, J η)`.
* `TauCeti.AlmostComplexStructure.exists_unitary_orthonormalBasis_of_norm_eq_one`,
  `exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation_of_norm_eq_one`, and
  `exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation`:
  existence of oriented unitary frames and completion of a unit vector in dimension four.
* `OrthonormalBasis.exists_almostComplexStructure_finFour`: every orthonormal four-frame carries
  an almost complex structure with `J e₀ = e₁` and `J e₂ = e₃`, without an orientation assumption.
* `OrthonormalBasis.complexCoords_two_almostComplexStructure_apply`,
  `TauCeti.AlmostComplexStructure.basisOfOrthonormalBasisFinFour_equivFun_apply`: for such a
  unitary frame, the complex coordinates `OrthonormalBasis.complexCoords` turn `J` into
  multiplication by `i`, and they are the coordinates of the complex basis `(e₀, e₂)` of `(V, J)`,
  hence a `ℂ`-linear equivalence from the complex vector space `(V, J)` to `ℂ²`.
  `OrthonormalBasis.complexCoords_two_unitary_apply` is the first statement for an orthogonal
  complex structure `J₀ : unitary (V →L[ℝ] V)`.
* `TauCeti.AlmostComplexStructure.unitaryGroupFrameEquiv`: for such a unitary frame and the form
  `Q v = -‖v‖²`, the isomorphism `U(2) ≃* U(V, J)` sending a unitary matrix to the rotation acting
  as that matrix in the complex coordinates (`complexCoords_unitaryGroupFrameEquiv_apply`,
  `complexCoords_unitaryGroupFrameEquiv_symm_apply`).
* `TauCeti.AlmostComplexStructure.exists_complexCoords_apply_eq_mulVec_of_norm_map`: a real linear
  map preserving norms and commuting with `J` acts as a unitary matrix in the complex coordinates
  of a unitary frame.
* `OrthonormalBasis.centralizerToUnitaryGroup`: for a unitary frame of an orthogonal complex
  structure `J₀ : unitary (V →L[ℝ] V)`, the continuous homomorphism `U(V, J₀) → U(2)` from the
  orthogonal transformations commuting with `J₀`, sending each to its matrix in the complex
  coordinates (`OrthonormalBasis.complexCoords_centralizerToUnitaryGroup_apply`,
  `OrthonormalBasis.coe_centralizerToUnitaryGroup_apply`,
  `OrthonormalBasis.continuous_centralizerToUnitaryGroup`).
* `OrthonormalBasis.unitaryGroupToCentralizer`: conversely, the orthogonal transformation commuting
  with `J₀` acting as a given unitary matrix in the complex coordinates
  (`OrthonormalBasis.complexCoords_unitaryGroupToCentralizer_apply`,
  `OrthonormalBasis.continuous_unitaryGroupToCentralizer`), inverse to
  `OrthonormalBasis.centralizerToUnitaryGroup`
  (`OrthonormalBasis.unitaryGroupToCentralizer_centralizerToUnitaryGroup`).
* `OrthonormalBasis.centralizerContinuousMulEquivUnitaryGroup`: the two maps together, as an
  isomorphism of topological groups `U(V, J₀) ≃ₜ* U(2)`.
* `TauCeti.AlmostComplexStructure.exists_complexCoords_eq_mulVec_complexCoords`,
  `OrthonormalBasis.exists_forall_centralizerToUnitaryGroup_eq_mul_mul_inv`: the complex
  coordinates of two unitary frames differ by a unitary matrix `U`, so changing the frame
  conjugates the matrices `OrthonormalBasis.centralizerToUnitaryGroup` by `U`.
* `OrthonormalBasis.detCircle_centralizerToUnitaryGroup_eq`: the complex determinant, the
  determinant of the matrix of `g` in a unitary frame, does not depend on the frame.
* `OrthonormalBasis.mul_eq_mul_of_forall_apply_eq`,
  `OrthonormalBasis.inv_apply_apply_eq_apply_inv_apply`,
  `OrthonormalBasis.inv_mul_mul_mem_centralizer`,
  `OrthonormalBasis.mul_mul_inv_mem_centralizer`,
  `OrthonormalBasis.centralizerToUnitaryGroup_inv_mul_mul`: an orthogonal transformation `g`
  carrying a unitary frame `e` of `J₀` to a unitary frame `e'` of another orthogonal complex
  structure `J₀'` intertwines `J₀` and `J₀'`, so conjugation by `g` carries `U(V, J₀')` to
  `U(V, J₀)` and back, and the matrix of `g⁻¹ h' g` in `e` is the matrix of `h'` in `e'`.
* `ContinuousLinearMap.orthonormal_adaptedFourFrame`, `ContinuousLinearMap.adaptedFourBasis`: for
  an orthogonal complex structure `K`, a unit vector `a` and a vector `c` with nonzero residual
  `ContinuousLinearMap.complexLineResidual`, the vectors `(a, K a, u, K u)`, with `u` the
  normalized residual of `c`, form an orthonormal basis.
* `OrthonormalBasis.apply_unitaryToAdaptedFourBasis_apply`,
  `OrthonormalBasis.continuousOn_unitaryToAdaptedFourBasis`: the orthogonal transformation
  carrying a basis adapted to `J₀` to the basis `(a, K a, u, K u)` intertwines `J₀` with `K`, and
  depends continuously on `K`.
* `TauCeti.AlmostComplexStructure.basisOfOrthonormalBasis`: for an orthonormal basis with
  `e (2k + 1) = J (e (2k))`, the vectors `e (2k)` form a basis of the complex vector space
  `(V, J)`, with coordinates `⟪e (2k), x⟫ + i ⟪e (2k + 1), x⟫`.
* `TauCeti.AlmostComplexStructure.basisOfOrthonormalBasisFinFour`: its case of an orthonormal
  four-frame with `J e₀ = e₁` and `J e₂ = e₃`, the basis `(e₀, e₂)` with coordinates
  `⟪e₀, x⟫ + i ⟪e₁, x⟫` and `⟪e₂, x⟫ + i ⟪e₃, x⟫`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I §5.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 2.1.
-/

public section

namespace TauCeti.AlmostComplexStructure

open Module
open scoped RealInnerProductSpace

section EvenDimension

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A unitary frame from `ℂⁿ`.** An orthogonal almost complex structure `J` on a
finite-dimensional real inner product space is multiplication by `i` in some real linear isometry
`Φ : ℂⁿ ≃ V`: `Φ (i • x) = J (Φ x)`. -/
theorem exists_linearIsometryEquiv_euclideanSpace (J : AlmostComplexStructure V)
    (hJ : ∀ v, ‖J v‖ = ‖v‖) :
    ∃ (n : ℕ) (Φ : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] V),
      ∀ x, Φ (Complex.I • x) = J (Φ x) := by
  let := J.complexInnerProductSpace hJ
  let := J.complexInnerProductSpace_isScalarTower hJ
  have hI (v : V) : Complex.I • v = J v := by
    rw [J.complexInnerProductSpace_smul_def hJ]
    simp
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  let b := stdOrthonormalBasis ℂ V
  let f : V ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (finrank ℂ V)) :=
    { b.repr.toLinearEquiv.restrictScalars ℝ with norm_map' := b.repr.norm_map }
  exact ⟨_, f.symm, fun x ↦ (b.repr.symm.map_smul Complex.I x).trans (hI _)⟩

/-- An orthogonal complex structure admits an orthonormal basis consisting of consecutive
pairs `(u₁, J u₁, …, uₙ, J uₙ)`, including the empty basis in dimension zero. -/
theorem exists_adapted_orthonormalBasis (J : AlmostComplexStructure V) (hJ : ∀ v, ‖J v‖ = ‖v‖)
    (n : ℕ) (hdim : finrank ℝ V = 2 * n) :
    ∃ b : OrthonormalBasis (Fin (2 * n)) ℝ V,
      ∀ k : Fin n, b ⟨2 * k.val + 1, by omega⟩ = J (b ⟨2 * k.val, by omega⟩) := by
  obtain ⟨m, Φ, hΦ⟩ := J.exists_linearIsometryEquiv_euclideanSpace hJ
  obtain rfl : m = n := by
    have h := Φ.toLinearEquiv.finrank_eq
    rw [hdim, ← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin] at h
    omega
  let e := Φ.symm.trans (complexEuclideanRealLinearIsometryEquiv m)
  refine ⟨OrthonormalBasis.ofRepr e, fun k ↦ ?_⟩
  have hsingle :
      (complexEuclideanRealLinearIsometryEquiv m).symm
          (EuclideanSpace.single ⟨2 * k.val + 1, by omega⟩ (1 : ℝ)) =
        Complex.I • (complexEuclideanRealLinearIsometryEquiv m).symm
          (EuclideanSpace.single ⟨2 * k.val, by omega⟩ (1 : ℝ)) := by
    ext j
    simp only [complexEuclideanRealLinearIsometryEquiv_symm_apply,
      PiLp.smul_apply, smul_eq_mul]
    simp only [PiLp.single_apply, Fin.ext_iff, complexRealIndexEquiv_apply_val]
    split_ifs <;> first | omega | norm_num
  simp only [OrthonormalBasis.coe_ofRepr, e, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_symm]
  rw [hsingle]
  exact hΦ _

end EvenDimension

section OrthonormalFour

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

end OrthonormalFour

end TauCeti.AlmostComplexStructure

/-! ### Adapted orthonormal bases depending continuously on the complex structure -/

namespace ContinuousLinearMap

open Module
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [Fact (finrank ℝ V = 4)]

end ContinuousLinearMap

namespace TauCeti.AlmostComplexStructure

open Module
open scoped RealInnerProductSpace

section DimensionFour

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]

end DimensionFour

section ComplexBasis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {J : AlmostComplexStructure V} {n : ℕ} {e : OrthonormalBasis (Fin (2 * n)) ℝ V}

section FinFour

variable {e : OrthonormalBasis (Fin 4) ℝ V}

end FinFour

end ComplexBasis

end TauCeti.AlmostComplexStructure

namespace TauCeti.SymplecticForm

open scoped RealInnerProductSpace

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] {ω : SymplecticForm V} {J : AlmostComplexStructure V}

end TauCeti.SymplecticForm

namespace OrthonormalBasis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section ComplexCoords

variable {J : TauCeti.AlmostComplexStructure V} {e : OrthonormalBasis (Fin 4) ℝ V}

end ComplexCoords

section UnitaryToAdaptedFourBasis

open Module
open scoped RealInnerProductSpace

variable [Fact (finrank ℝ V = 4)] [CompleteSpace V]

variable {β : OrthonormalBasis (Fin 4) ℝ V} {c : V} {K : unitary (V →L[ℝ] V)}

end UnitaryToAdaptedFourBasis

end OrthonormalBasis

namespace TauCeti.AlmostComplexStructure

section UnitaryGroupFrame

open scoped Matrix

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {J : AlmostComplexStructure V} {e : OrthonormalBasis (Fin 4) ℝ V} {Q : QuadraticForm ℝ V}

end UnitaryGroupFrame

end TauCeti.AlmostComplexStructure

namespace OrthonormalBasis

section CentralizerUnitaryGroup

open scoped Matrix

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (e : OrthonormalBasis (Fin 4) ℝ V) {J₀ : unitary (V →L[ℝ] V)}
  (hJ₀ : ∀ v, (J₀ : V →L[ℝ] V) ((J₀ : V →L[ℝ] V) v) = -v)
  (h₀ : (J₀ : V →L[ℝ] V) (e 0) = e 1) (h₂ : (J₀ : V →L[ℝ] V) (e 2) = e 3)

variable (e' : OrthonormalBasis (Fin 4) ℝ V) (h₀' : (J₀ : V →L[ℝ] V) (e' 0) = e' 1)
  (h₂' : (J₀ : V →L[ℝ] V) (e' 2) = e' 3)

end CentralizerUnitaryGroup

/-! ### Changing the complex structure -/

section ChangeComplexStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (e : OrthonormalBasis (Fin 4) ℝ V) {J₀ J₀' : unitary (V →L[ℝ] V)}
  (hJ₀ : ∀ v, (J₀ : V →L[ℝ] V) ((J₀ : V →L[ℝ] V) v) = -v)
  (h₀ : (J₀ : V →L[ℝ] V) (e 0) = e 1) (h₂ : (J₀ : V →L[ℝ] V) (e 2) = e 3)
  (e' : OrthonormalBasis (Fin 4) ℝ V) (hJ₀' : ∀ v, (J₀' : V →L[ℝ] V) ((J₀' : V →L[ℝ] V) v) = -v)
  (h₀' : (J₀' : V →L[ℝ] V) (e' 0) = e' 1) (h₂' : (J₀' : V →L[ℝ] V) (e' 2) = e' 3)
  {g : unitary (V →L[ℝ] V)} (hg : ∀ i, (g : V →L[ℝ] V) (e i) = e' i)

end ChangeComplexStructure

end OrthonormalBasis
