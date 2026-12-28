/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/Monoidal/Summand.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Algebra.Homology.Monoidal.Basic

/-!
# The monoidal structure of homological complexes on homogeneous summands

Mathlib's `HomologicalComplex.monoidalCategory` totalizes the degreewise tensor product, so every
structural map of a monoidal category of homological complexes, such as
`CochainComplex (ModuleCat R) ℤ` or `ChainComplex C ℕ`, is assembled from maps on the homogeneous
summands `X.X p ⊗ Y.X q` of `X ⊗ Y`.  Mathlib states the component formulas for the auxiliary
constructions the monoidal structure is built from — `HomologicalComplex.mapBifunctorMap`,
`HomologicalComplex.leftUnitor'`, `HomologicalComplex.rightUnitor'` and
`HomologicalComplex.mapBifunctorAssociatorX` — but not for `⊗ₘ`, the whiskerings, `λ_`, `ρ_` and
`α_` themselves.  This file supplies that last step, so that a calculation on homogeneous summands
never has to unfold the monoidal structure.  The formulas are stated for homological complexes of
any shape `c` on an additive monoid `I` of degrees with `[DecidableEq I]` and `c.TensorSigns`, in
any preadditive monoidal category whose tensor product is additive in each variable.
`HomologicalComplex.ι_tensorHom` and
`HomologicalComplex.XIsoOfEq_hom_tensorHom_XIsoOfEq_hom_ιTensorObj` assume only that the tensor
products of complexes they involve exist.  The formulas for the monoidal structure itself assume in
addition what Mathlib's `HomologicalComplex.monoidalCategoryStruct` needs: tensor products of
graded objects with good associativity (`GradedObject.HasTensor`,
`GradedObject.HasGoodTensor₁₂Tensor` and `GradedObject.HasGoodTensorTensor₂₃`), and a zero
object, from which, with the additivity of the tensor product, follows the preservation of the
empty colimit that Mathlib also assumes.  The evaluation of `HomologicalComplex.ι_tensorHom` on
pure tensors of modules, `HomologicalComplex.ι_tensorHom_apply`, is in
`TauCeti/Algebra/Homology/ModuleCat/Tensor.lean`.  The identification of `⊗ₘ`, `◁` and `▷` with
totalizations of morphisms, on which these formulas rest, is in
`TauCeti/Algebra/Homology/Monoidal/Basic.lean`.

## Main results

* `HomologicalComplex.hasCoproduct_diagonal`: the tensor product of two complexes provides the
  coproduct of the homogeneous summands `K.X p ⊗ E.X q` with `p + q = n`.
* `CategoryTheory.Functor.map_tensorObj_hom_ext`: extensionality on mapped tensor summands
  for a functor preserving the diagonal coproduct.
* `HomologicalComplex.ι_tensorHom` and `HomologicalComplex.ι_tensorHom_f`: the tensor product of
  two morphisms on a homogeneous summand, for `HomologicalComplex.tensorHom` and for `⊗ₘ`.
* `HomologicalComplex.XIsoOfEq_hom_tensorHom_XIsoOfEq_hom_ιTensorObj`: identifying the degrees of
  the two factors of a homogeneous summand along equalities of indices.
* `HomologicalComplex.ιTensorObj_comp_XIsoOfEq_hom`: identifying the total degree of a homogeneous
  summand along an equality of indices.
* `HomologicalComplex.ι_whiskerLeft` and `HomologicalComplex.ι_whiskerRight`: the two whiskerings
  on a homogeneous summand.
* `HomologicalComplex.leftUnitor_inv_f` and `HomologicalComplex.rightUnitor_inv_f`: the degreewise
  components of the inverse unitors, through the degree-`0` summand of `𝟙_ _`.
* `HomologicalComplex.ι_leftUnitor_hom_f` and `HomologicalComplex.ι_rightUnitor_hom_f`: the
  unitors on the summands `(𝟙_ _).X 0 ⊗ X.X j` and `X.X j ⊗ (𝟙_ _).X 0`.
* `HomologicalComplex.mapBifunctor₁₂.ι_eq_whiskerRight` and
  `HomologicalComplex.mapBifunctor₂₃.ι_eq_whiskerLeft`: the inclusions of the summand
  `X.X p ⊗ Y.X q ⊗ Z.X r` into `(X ⊗ Y) ⊗ Z` and `X ⊗ (Y ⊗ Z)` via whiskered `ιTensorObj`.
* `HomologicalComplex.ι_ι_associator_hom` and `HomologicalComplex.ι_ι_associator_inv`: the
  associator and its inverse on the summand `X.X p ⊗ Y.X q ⊗ Z.X r`, with arbitrary intermediate
  degrees.

The analogous formulas for the differential of a tensor product are in
`TauCeti/Algebra/Homology/Monoidal/Tensor/Differential.lean`.  For
`HomologicalComplex.tensorObj X Y` of any shape `c` with tensor signs,
`HomologicalComplex.ιTensorObj_d_of_rel` applies when both summand degrees have outgoing shape
relations (`c.Rel p p'` and `c.Rel q q'`) towards the target degree `j'` with `p' + q = j'` (the
tensor signs then force `p + q' = j'`).  When one factor has no outgoing shape relation and the
other has one landing in `j'` (`p + q' = j'`, resp. `p' + q = j'`), use the boundary rules
`HomologicalComplex.ιTensorObj_d_of_not_rel_left` and
`HomologicalComplex.ιTensorObj_d_of_not_rel_right`; when neither factor has an outgoing shape
relation, `HomologicalComplex.ιTensorObj_d_eq_zero` gives zero.  For the monoidal tensor product
`X ⊗ Y`, `HomologicalComplex.tensor_d` identifies its differential with that of
`HomologicalComplex.tensorObj X Y` for any shape with tensor signs, and
`HomologicalComplex.ιTensorObj_tensor_d` specializes the formula to `X ⊗ Y` of cochain complexes
indexed by `ℤ`.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace HomologicalComplex

section General

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  [(curriedTensor C).Additive] [∀ (X₁ : C), ((curriedTensor C).obj X₁).Additive]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]

/-- The tensor product of two morphisms of homological complexes, restricted to a homogeneous
summand, is the tensor product of their components.  Mathlib states this only for
`HomologicalComplex.mapBifunctorMap`, by which `⊗ₘ` is defined.  It is not `@[simp]`: its
left-hand side is already rewritten by Mathlib's simp lemma `HomologicalComplex.ι_mapBifunctorMap`,
into the composite of the two whiskerings. -/
@[reassoc]
lemma ι_tensorHom {K₁ K₂ L₁ L₂ : HomologicalComplex C c} (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂)
    [HasTensor K₁ K₂] [HasTensor L₁ L₂]
    (i₁ i₂ j : I) (h : i₁ + i₂ = j) :
    ιTensorObj K₁ K₂ i₁ i₂ j h ≫ (tensorHom f₁ f₂).f j =
      (f₁.f i₁ ⊗ₘ f₂.f i₂) ≫ ιTensorObj L₁ L₂ i₁ i₂ j h := by
  refine (ι_mapBifunctorMap _ _ _ _ _ _ _ _).trans ?_
  simp [tensorHom_def]

-- Mathlib's monoidal structure assumes that tensoring preserves the empty colimit; here this
-- follows from the zero object and the additivity of the tensor product, as in
-- `TauCeti/Algebra/Homology/Monoidal/Basic.lean`.
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable [HasZeroObject C] [∀ (X₁ X₂ : GradedObject I C), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- The tensor product `⊗ₘ` of two morphisms in the monoidal category of homological complexes,
restricted to a homogeneous summand, is the tensor product of their components.
`HomologicalComplex.ι_tensorHom` states this for `HomologicalComplex.tensorHom`, which needs only
the two tensor products involved to exist. -/
@[reassoc (attr := simp)]
lemma ι_tensorHom_f {K₁ K₂ L₁ L₂ : HomologicalComplex C c} (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂)
    (i₁ i₂ j : I) (h : i₁ + i₂ = j) :
    ιTensorObj K₁ K₂ i₁ i₂ j h ≫ (f₁ ⊗ₘ f₂).f j =
      (f₁.f i₁ ⊗ₘ f₂.f i₂) ≫ ιTensorObj L₁ L₂ i₁ i₂ j h := by
  rw [tensorHom_eq_mapBifunctorMap]
  exact ι_tensorHom f₁ f₂ i₁ i₂ j h

/-- Left whiskering of homological complexes, restricted to a homogeneous summand, is left
whiskering of the summand. -/
@[reassoc (attr := simp)]
lemma ι_whiskerLeft (X : HomologicalComplex C c)
    {Y Z : HomologicalComplex C c} (g : Y ⟶ Z) (p q j : I) (h : p + q = j) :
    ιTensorObj X Y p q j h ≫ (X ◁ g).f j = (X.X p ◁ g.f q) ≫ ιTensorObj X Z p q j h := by
  rw [whiskerLeft_eq_mapBifunctorMap, ι_tensorHom, id_f, id_tensorHom]

/-- Right whiskering of homological complexes, restricted to a homogeneous summand, is
right whiskering of the summand. -/
@[reassoc (attr := simp)]
lemma ι_whiskerRight {X Y : HomologicalComplex C c} (f : X ⟶ Y)
    (Z : HomologicalComplex C c) (p q j : I) (h : p + q = j) :
    ιTensorObj X Z p q j h ≫ (f ▷ Z).f j = (f.f p ▷ Z.X q) ≫ ιTensorObj Y Z p q j h := by
  rw [whiskerRight_eq_mapBifunctorMap, ι_tensorHom, id_f, tensorHom_id]

end General

end HomologicalComplex

namespace CategoryTheory.Functor

open HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [Preadditive C]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]

end CategoryTheory.Functor
