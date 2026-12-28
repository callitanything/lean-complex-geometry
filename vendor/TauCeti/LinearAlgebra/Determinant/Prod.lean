/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/Determinant/Prod.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Determinants of linear maps on products

This file collects determinant formulas for linear maps, linear equivalences, and bases on
products of modules:

* endomorphisms of `R × R` in the standard basis `Module.Basis.finTwoProd R` and their action on
  wedge products of two linear forms (`LinearMap.det_finTwoProd`,
  `LinearMap.det_mul_wedge_finTwoProd`);
* endomorphisms of `K × V` fixing the second component (`LinearMap.det_eq_fst_of_snd_eq`);
* block lower triangular endomorphisms of `M₁ × M₂`, product and `skewProd` automorphisms, changes
  between product bases, shears, and endomorphisms conjugate by a shear to a block triangular map
  with involutive diagonal blocks.

For `R × R`, `LinearMap.det_finTwoProd` is `Matrix.det_fin_two` read through the basis
`Module.Basis.finTwoProd R`, giving the Jacobian determinant in the change of variables formula for
maps of the plane `ℝ × ℝ`, and `LinearMap.det_mul_wedge_finTwoProd` is the transformation rule of a
two-form on the plane under pullback.

## Main results

* `Module.Basis.coe_finTwoProd`: the vectors of the basis `Module.Basis.finTwoProd R`.
* `Module.Basis.det_finTwoProd_apply`: the determinant of two vectors of `R × R` with respect to
  the basis `Module.Basis.finTwoProd R`.
* `LinearMap.det_finTwoProd`: the determinant of an endomorphism of `R × R`.
* `LinearMap.det_mul_wedge_finTwoProd`: an endomorphism of `R × R` multiplies the wedge product
  of two linear forms by its determinant.
* `LinearMap.det_eq_fst_of_snd_eq`: the determinant of an endomorphism of `K × V` fixing the
  second component.
* `LinearMap.det_eq_det_mul_det_of_fst_apply_inr`: a block lower triangular endomorphism
  `(x, y) ↦ (a x, c x + d y)` of `M₁ × M₂` has determinant `det a * det d`, and
  `LinearMap.det_eq_det_snd_comp_comp_inr` is the case `a = id`.
* `LinearMap.det_comp_inr_eq_det_prod_mul`: for a linear map `A : R × M₁ → M₁` with a kernel
  vector `w`, `det (A ∘ inr) = det Ψ * w.1` with `Ψ (ξ, a) = (A (a, ξ), ℓ ξ)` and `ℓ w.2 = 1`.
* `LinearEquiv.det_prodCongr`: `det (e₁.prodCongr e₂) = det e₁ * det e₂` for finite free
  modules; this is `LinearMap.det_prodMap` for linear equivalences.
* `LinearEquiv.det_skewProd`: the same determinant formula for block triangular automorphisms,
  independently of the off-diagonal block.
* `Module.Basis.det_prod`: changes between product bases have the product determinant.
* `LinearMap.det_shear`, `LinearMap.det_coe_shear`: the determinant of a shear is one, read as a
  linear equivalence or as a linear map, including when `V × W` has no finite basis.
* `LinearMap.det_eq_one_of_add_smul_eq_of_involutive`: an endomorphism of `V × V` conjugate by a
  shear to a block triangular map with an involution on both diagonal blocks has determinant one.
* `Module.End.det_blockTriangular`: the determinant of a block upper triangular endomorphism
  `a.blockTriangular b x` is `det a * det b`.
-/

public section

namespace Module.Basis

end Module.Basis

namespace LinearMap

variable {R : Type*} [CommRing R]

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

end Field

section BlockLowerTriangular

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [Module.Free R M₁] [Module.Finite R M₁] [Module.Free R M₂] [Module.Finite R M₂]

end BlockLowerTriangular

end LinearMap

namespace LinearEquiv

section CommRing

variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [Module.Free R M₁] [Module.Finite R M₁] [Module.Free R M₂] [Module.Finite R M₂]

end CommRing

end LinearEquiv

namespace Module.Basis

variable {R E F ι κ : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The determinant of a change between product bases is the product of the two factor
change-of-basis determinants. -/
theorem det_prod (b b' : Basis ι R E) (c c' : Basis κ R F) :
    (b.prod c).det (b'.prod c') = b.det b' * c.det c' := by
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply]
  have he : (b.prod c).toMatrix (b'.prod c') =
      Matrix.fromBlocks (b.toMatrix b') 0 0 (c.toMatrix c') := by
    ext i j
    cases i <;> cases j <;>
      simp [Basis.toMatrix_apply]
  rw [he, Matrix.det_fromBlocks_zero₂₁]

end Module.Basis

namespace LinearMap

end LinearMap

namespace Module.End

end Module.End
