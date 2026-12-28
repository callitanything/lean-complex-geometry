/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/ModuleCat/Tensor.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.Algebra.Homology.Monoidal.Summand
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Symmetry

/-!
# Morphisms of complexes of modules on pure tensors

For homological complexes of modules over a commutative ring, this file computes the structure
maps of the tensor product on a pure tensor `x ⊗ₜ y` in a homogeneous summand `K.X p ⊗ L.X q`. They
are the elementwise forms of the summand lemmas of
`TauCeti/Algebra/Homology/Monoidal/Summand.lean`, `TauCeti/Algebra/Homology/Monoidal/Tensor/`
`Differential.lean` and `TauCeti/Algebra/Homology/Monoidal/Tensor/Symmetry.lean`, which hold in any
preadditive monoidal category. The tensor product of two morphisms and the whiskerings send a pure
tensor to the pure tensor of the images. The differential satisfies the Leibniz rule with the tensor
signs of the complex shape. The signed interchange sends `x ⊗ y` to `σ p q • y ⊗ x`. On the summands
`R ⊗ K.X j` of `𝟙_ _ ⊗ K` and `K.X j ⊗ R` of `K ⊗ 𝟙_ _`, the left and right unitors are the scalar
multiplication, and the associator
regroups `(x ⊗ y) ⊗ z` as `x ⊗ (y ⊗ z)` with no sign. Morphisms out of a term of the tensor product
are determined by their values on such pure tensors.

## Main results

* `HomologicalComplex.ι_tensorHom_apply`: the tensor product of two morphisms of complexes of
  modules on a pure tensor in a homogeneous summand.
* `HomologicalComplex.d_ιTensorObj_tmul`: the Leibniz rule for the differential of the tensor
  product on pure tensors.
* `HomologicalComplex.tensorObj_X_hom_ext`: morphisms out of a term of the tensor product agree
  once they agree on pure tensors in every homogeneous summand.
* `HomologicalComplex.tensorBraiding_hom_f_ιTensorObj_tmul` and
  `HomologicalComplex.tensorBraiding_inv_f_ιTensorObj_tmul`: the signed interchange and its
  inverse on pure tensors.
* `HomologicalComplex.leftUnitor_hom_f_ιTensorObj_tmul`: on the summand `R ⊗ K.X j` of
  `𝟙_ _ ⊗ K`, the left unitor `𝟙_ _ ⊗ K ≅ K` is the scalar multiplication, and
  `HomologicalComplex.leftUnitor_inv_f_apply`: its inverse sends `x` to `1 ⊗ x`.
* `HomologicalComplex.rightUnitor_hom_f_ιTensorObj_tmul` and
  `HomologicalComplex.rightUnitor_inv_f_apply`: the same for the right unitor `K ⊗ 𝟙_ _ ≅ K`.
* `HomologicalComplex.eq_smul_singleObjXSelf_inv_one`: an element of the degree-`0` term of the
  unit complex is a multiple of the element corresponding to `1`.
* `HomologicalComplex.tensorUnit_hom_ext`: morphisms out of the tensor unit agree once they agree
  on `1` in degree zero.
* `HomologicalComplex.whiskerRight_f_ιTensorObj_tmul` and
  `HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul`: the whiskerings on pure tensors.
* `HomologicalComplex.associator_hom_f_ιTensorObj_tmul` and
  `HomologicalComplex.associator_inv_f_ιTensorObj_tmul`: the associator and its inverse on pure
  tensors.
-/
public section

open CategoryTheory MonoidalCategory

universe v

namespace HomologicalComplex

variable {R : Type v} [CommRing R]
variable {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]

/-- The tensor product of two morphisms of homological complexes of modules on a pure tensor in a
homogeneous summand: the tensor product of the components. -/
lemma ι_tensorHom_apply {K₁ K₂ L₁ L₂ : HomologicalComplex (ModuleCat.{v} R) c} (f₁ : K₁ ⟶ L₁)
    (f₂ : K₂ ⟶ L₂) [HasTensor K₁ K₂] [HasTensor L₁ L₂] (i₁ i₂ j : I) (h : i₁ + i₂ = j)
    (a : K₁.X i₁) (b : K₂.X i₂) :
    (tensorHom f₁ f₂).f j ((ιTensorObj K₁ K₂ i₁ i₂ j h).hom (a ⊗ₜ[R] b)) =
      (ιTensorObj L₁ L₂ i₁ i₂ j h).hom (f₁.f i₁ a ⊗ₜ[R] f₂.f i₂ b) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ι_tensorHom f₁ f₂ i₁ i₂ j h)) (a ⊗ₜ[R] b)

section Braiding

variable [TotalComplexShapeSymmetry c c c]

end Braiding

section Unitor

variable [∀ (X₁ X₂ : GradedObject I (ModuleCat.{v} R)), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I (ModuleCat.{v} R)), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I (ModuleCat.{v} R)), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

open scoped TensorProduct

end Unitor

end HomologicalComplex
