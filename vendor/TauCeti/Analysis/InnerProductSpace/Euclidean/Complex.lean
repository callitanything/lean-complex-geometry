/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/Euclidean/Complex.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.Complex.Orientation
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import TauCeti.Analysis.Normed.Module.Complexification
public import TauCeti.LinearAlgebra.Pi
public import TauCeti.Topology.PiCurry

/-!
# Real Euclidean coordinates of complex Euclidean space

`TauCeti.complexEuclideanRealLinearIsometryEquiv` identifies complex Euclidean space, regarded
as a real inner product space, with real Euclidean space of twice the dimension. Each real part
is immediately followed by its imaginary part, including in dimension zero.

The construction uses Mathlib's `Pi.orthonormalBasis` and `Complex.orthonormalBasisOneI`
together with the norm-preserving reindexing `LinearIsometryEquiv.piLpCongrLeft`. Because this
basis ordering agrees with `Module.Basis.complexToReal` reindexed by
`TauCeti.complexRealIndexEquiv`, the coordinate equivalence carries the canonical real orientation
`TauCeti.complexOrientation` of `EuclideanSpace ℂ (Fin n)` to the standard orientation of
`EuclideanSpace ℝ (Fin (2 * n))`
(`TauCeti.map_complexEuclideanRealLinearIsometryEquiv_complexOrientation`). The resulting isometry
can transport real manifold models and orientations without changing their chart carriers.

`TauCeti.complexEuclideanEquivRealProd` keeps the real and imaginary parts in separate blocks.
For any index type `ι`, the map `z ↦ (Re z, Im z)` is a continuous real-linear equivalence
from `EuclideanSpace ℂ ι` to `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι` in the product topology.
When `ι` is finite, its inverse `(x, y) ↦ x + i y` carries the sum of the real inner products to
`Re ⟪·, ·⟫_ℂ` (`TauCeti.real_inner_complexEuclideanEquivRealProd_symm`), and in particular
`‖x‖² + ‖y‖²` to `‖x + i y‖²` (`TauCeti.norm_complexEuclideanEquivRealProd_symm_sq`).

In dimension two, `TauCeti.euclideanULiftComplexEquiv` reads the Euclidean plane
`EuclideanSpace ℝ (ULift (Fin 2))` as `ℂ` through `x ↦ x₀ + x₁ i`, sending the standard basis to
the basis `(1, i)`; its inverse has coordinates the real and imaginary parts.

Its components and the embedding `x ↦ x + i 0` are also available separately, as the continuous
real-linear maps `EuclideanSpace.reCLM`, `EuclideanSpace.imCLM : EuclideanSpace ℂ ι →L[ℝ]
EuclideanSpace ℝ ι` and `EuclideanSpace.ofRealCLM : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℂ ι`,
each of operator norm at most `1` when `ι` is finite. They pass real operators on spaces of
`ℝⁿ`-valued functions to complex ones.
-/

public section

namespace TauCeti

/-- The standard real coordinates of complex Euclidean space, preserving the Euclidean norm.
Each real part is immediately followed by the corresponding imaginary part. -/
noncomputable def complexEuclideanRealLinearIsometryEquiv (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  (Pi.orthonormalBasis (fun _ : Fin n ↦ Complex.orthonormalBasisOneI)).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      ((Equiv.sigmaEquivProd (Fin n) (Fin 2)).trans (complexRealIndexEquiv n)))

/-- The coordinates are read through the real basis `(1, I)` of `ℂ`. At an interleaved index,
`simp` uses this formula before the general quotient and remainder formula. -/
@[simp↓ high]
theorem complexEuclideanRealLinearIsometryEquiv_apply_complexRealIndexEquiv {n : ℕ}
    (v : EuclideanSpace ℂ (Fin n)) (j : Fin n) (a : Fin 2) :
    complexEuclideanRealLinearIsometryEquiv n v (complexRealIndexEquiv n (j, a)) =
      Complex.basisOneI.repr (v j) a := by
  simp only [complexEuclideanRealLinearIsometryEquiv, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.sigmaEquivProd_symm_apply]
  simpa only [WithLp.toLp_ofLp, Complex.orthonormalBasisOneI_repr_apply,
    Complex.coe_basisOneI_repr] using
    (Pi.orthonormalBasis_repr (fun _ : Fin n ↦ Complex.orthonormalBasisOneI) v.ofLp ⟨j, a⟩)

/-- The even coordinates are the real parts. -/
theorem complexEuclideanRealLinearIsometryEquiv_apply_re {n : ℕ}
    (v : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    complexEuclideanRealLinearIsometryEquiv n v (complexRealIndexEquiv n (j, 0)) = (v j).re := by
  simp

/-- The odd coordinates are the imaginary parts. -/
theorem complexEuclideanRealLinearIsometryEquiv_apply_im {n : ℕ}
    (v : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    complexEuclideanRealLinearIsometryEquiv n v (complexRealIndexEquiv n (j, 1)) = (v j).im := by
  simp

/-- The inverse reconstructs each complex coordinate from its real and imaginary parts. -/
@[simp↓]
theorem complexEuclideanRealLinearIsometryEquiv_symm_apply {n : ℕ}
    (v : EuclideanSpace ℝ (Fin (2 * n))) (j : Fin n) :
    (complexEuclideanRealLinearIsometryEquiv n).symm v j =
      (v (complexRealIndexEquiv n (j, 0)) : ℂ) +
        v (complexRealIndexEquiv n (j, 1)) * Complex.I := by
  obtain ⟨z, rfl⟩ := (complexEuclideanRealLinearIsometryEquiv n).surjective v
  rw [LinearIsometryEquiv.symm_apply_apply, complexEuclideanRealLinearIsometryEquiv_apply_re,
    complexEuclideanRealLinearIsometryEquiv_apply_im, Complex.re_add_im]

/-! ### Real and imaginary parts -/

section RealProd

open scoped InnerProductSpace

variable (ι : Type*)

variable {ι}

section Fintype

variable [Fintype ι]

end Fintype

end RealProd

/-! ### The Euclidean plane as `ℂ` -/

section Plane

universe w

open Module

end Plane

end TauCeti

/-! ### Componentwise real part, imaginary part and embedding -/

namespace EuclideanSpace

open TauCeti

variable {ι : Type*}

section Norm

variable [Fintype ι]

end Norm

end EuclideanSpace
