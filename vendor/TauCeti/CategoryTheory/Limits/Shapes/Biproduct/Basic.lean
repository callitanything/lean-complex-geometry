/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
-- Modified copy of TauCeti/CategoryTheory/Limits/Shapes/Biproduct/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Binary biproduct squares

This file records generic categorical properties of binary biproducts. A biproduct map factors
through the maps obtained by changing one summand at a time, and the squares obtained by adjoining
an identity summand are pushouts or pullbacks. The biproduct of two cokernels is the cokernel of
the biproduct of the two morphisms (`CategoryTheory.Limits.CokernelCofork.isColimitBiprod`); this
is the biproduct analogue of Mathlib's `CategoryTheory.Limits.CokernelCofork.isColimitTensor`.
For functors preserving zero morphisms, biproduct preservation is stable under composition
and follows from preservation of products and coproducts of the same shape. The short complex
of a mapped commutative square agrees with the mapped short complex through the canonical
biproduct comparison.

In a category with zero morphisms, a zero object and binary biproducts give all finite biproducts
(`TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts`), and a biproduct indexed by
`Option J` splits off its `none` summand (`TauCeti.biproductOptionIso`); the latter is the
inductive step for computing additive invariants of finite biproducts, with explicit factorizations
of `biproduct.desc` and `biproduct.lift` through an isomorphism on the `some` summands
(`TauCeti.biproductOptionIso_hom_comp_biprod_desc`,
`TauCeti.biprod_lift_comp_biproductOptionIso_inv`). Similarly, `TauCeti.biproductSumIso` splits a
sum-indexed biproduct into its two indexed parts. A biproduct `⨁ f` is the binary biproduct of
one summand `f j` and the biproduct of the remaining summands (`TauCeti.biproductSubtypeNeIso`),
which is the inductive step of arguments that peel off one summand at a time; in a preadditive
category the underlying decomposition of the identity is
`TauCeti.biproduct_π_ι_add_toSubtype_fromSubtype`. Restricting a biproduct to the summands
satisfying a predicate `p` is an isomorphism whenever all excluded summands are zero objects
(`TauCeti.biproductSubtypeIsoOfIsZero`). Reindexing the family of a biproduct descent or lift along
an equivalence preserves and reflects being an isomorphism
(`TauCeti.isIso_biproductDesc_iff_of_equiv`, `TauCeti.isIso_biproductLift_iff_of_equiv`), and so
does changing the summands and the target along isomorphisms compatible with the family
(`TauCeti.isIso_biproductDesc_iff_of_comp_eq`). A
biproduct over an empty index type is zero (`TauCeti.isZero_biproduct_of_isEmpty`). The comparison
isomorphism between the points of two limit bicones of one family carries inclusions to inclusions
(`CategoryTheory.Limits.Bicone.ι_comp_conePointUniqueUpToIso_hom`). The point of a bilimit
bicone is zero exactly when every summand is
(`CategoryTheory.Limits.Bicone.IsBilimit.isZero_pt_iff`). An object `P` is zero if the
endomorphisms of `P ⊞ P` commute
(`CategoryTheory.Limits.isZero_of_hasBinaryBiproduct_of_comp_comm`), since `fst ≫ inr` and
`snd ≫ inl` commute only then.
An additive functor which
kills one summand of a binary biproduct inverts the projection onto the other
(`CategoryTheory.Functor.isIso_map_biprod_fst_of_isZero`), and its comparison
`F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y` with the sign `-1` on the second component turns the image of a
Mayer–Vietoris sequence into a Mayer–Vietoris sequence (`CategoryTheory.Functor.mapBiprodNegIso`).
The biproduct comparison
`F.obj (X ⊞ Y) ⟶ F.obj X ⊞ F.obj Y` is natural (`CategoryTheory.Functor.biprodComparison_natural`)
and compatible with lifts. Unlike the `Functor.mapBiprod` lemmas, these statements need no
preservation hypothesis. For a functor preserving a binary biproduct, the inverse of
`Functor.mapBiprod` followed by the images of the projections is the pair of projections
(`CategoryTheory.Functor.mapBiprod_inv_map_fst`, `CategoryTheory.Functor.mapBiprod_inv_map_snd`),
and morphisms into `F.obj (X ⊞ Y)` are determined by their composites with the images of the
projections (`CategoryTheory.Functor.map_biprod_hom_ext`). Commutative squares into the images
under a functor combine into squares through lifts into and descents out of binary biproducts
(`CategoryTheory.Functor.comp_map_biprod_lift` and `CategoryTheory.Functor.biprod_desc_comp_map`).
For a functor preserving zero morphisms, the comparison maps
`biprod.lift (F.map biprod.fst) (F.map biprod.snd)` and
`biprod.desc (F.map biprod.inl) (F.map biprod.inr)`, the simp normal forms of the two components
of `Functor.mapBiprod`, carry `F` of the inclusions to the inclusions and the projections to `F` of
the projections (`CategoryTheory.Functor.map_biprod_inl_comp_biprod_lift_map`,
`CategoryTheory.Functor.biprod_desc_map_comp_map_biprod_fst` and their siblings); again no
preservation hypothesis is needed. When `F` preserves the biproduct and its target is
preadditive, an automorphism of `F(X ⊞ Y)` which fixes `F` of the first inclusion and induces the
identity along `F` of the second projection becomes, under `F.mapBiprod X Y`, the unipotent
automorphism given by its off-diagonal block
(`CategoryTheory.Functor.mapBiprod_symm_trans_trans_eq_unipotentLower`).
For a functor out of `Cᵒᵖ`, the comparison `F.obj (op (X ⊞ Y)) ≅ F.obj (op X) ⊞ F.obj (op Y)`
through `biprod.opIso` has inverse given by the images of the projections
(`CategoryTheory.Functor.mapIso_biprod_opIso_trans_mapBiprod_inv`), and it identifies the lift of
the images of two maps `f`, `g` with the image of `biprod.desc f g`
(`CategoryTheory.Functor.biprod_lift_map_op_comp_mapIso_biprod_opIso_trans_mapBiprod_inv`).
-/

public section

namespace CategoryTheory.CommSq

open Limits

universe v w u u'

end CategoryTheory.CommSq

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v w w' u u'

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

variable {J : Type w} (f : Option J → C) [HasBiproduct f]
  [HasBiproduct fun j => f (some j)] [HasBinaryBiproduct (f none) (⨁ fun j => f (some j))]

/-- A biproduct indexed by `Option J` is the binary biproduct of its `none` summand and the
biproduct of the remaining summands. -/
noncomputable def biproductOptionIso : ⨁ f ≅ f none ⊞ ⨁ fun j => f (some j) where
  hom := biprod.lift (biproduct.π f none) (biproduct.lift fun j => biproduct.π f (some j))
  inv := biproduct.lift fun j => match j with
    | none => biprod.fst
    | some j => biprod.snd ≫ biproduct.π _ j
  hom_inv_id := by
    apply biproduct.hom_ext
    rintro (_ | j) <;> simp
  inv_hom_id := by
    apply biprod.hom_ext
    · simp
    · apply biproduct.hom_ext
      intro j
      simp

end TauCeti

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v w u

section IsEmpty

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A biproduct over an empty index type is zero. -/
theorem isZero_biproduct_of_isEmpty {J : Type w} [IsEmpty J] (f : J → C) [HasBiproduct f] :
    IsZero (⨁ f) :=
  (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun j ↦ isEmptyElim j)

end IsEmpty

section SubtypeNe

variable {C : Type u} [Category.{v} C] {J : Type w} (f : J → C) (j : J)

section Additive

variable [Preadditive C] [HasBiproduct f] [HasBiproduct (Subtype.restrict (· ≠ j) f)]

end Additive

variable [HasZeroMorphisms C] [HasBiproduct f] [HasBiproduct (Subtype.restrict (· ≠ j) f)]
  [HasBinaryBiproduct (f j) (⨁ Subtype.restrict (· ≠ j) f)]

end SubtypeNe

section SubtypeZero

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {J : Type w} (f : J → C) (p : J → Prop)
  [HasBiproduct f] [HasBiproduct (Subtype.restrict p f)]

end SubtypeZero

section Reindex

universe w'

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {J : Type w} {K : Type w'}
  (e : J ≃ K) {M : K → C} [HasBiproduct M] [HasBiproduct fun a ↦ M (e a)]

end Reindex

section Comp

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {J : Type w} {X X' : J → C}
  [HasBiproduct X] [HasBiproduct X'] {Y Y' : C}

end Comp

end TauCeti

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Type u'} [Category.{w'} D] [HasZeroMorphisms D]
  {E : Type*} [Category* E] [HasZeroMorphisms E]

/-- A functor preserving zero morphisms, products and coproducts of shape `J` preserves
biproducts of that shape. -/
instance (priority := 100) preservesBiproductsOfShape_of_preservesLimits_and_colimits
    (J : Type w) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesLimitsOfShape (Discrete J) F] [PreservesColimitsOfShape (Discrete J) F] :
    PreservesBiproductsOfShape J F where
  preserves := fun {f} => { preserves := fun {b} hb => ⟨{
    isLimit := IsLimit.ofIsoLimit
      ((IsLimit.postcomposeHomEquiv (Discrete.compNatIsoDiscrete _ _) _).symm
        (isLimitOfPreserves F hb.isLimit))
      (Cone.ext (Iso.refl (F.obj b.pt)) (by
        rintro ⟨j⟩
        -- Unfold `Cone.postcompose`, `Functor.mapCone`, `Bicone.toCone` and
        -- `Functor.mapBicone`, including their composite discrete endpoints.
        -- `Discrete.compNatIsoDiscrete` contributes identities. Projection rewrites alone
        -- leave these endpoint types opaque, so the identity laws need this conversion.
        change F.map (b.π j) ≫ 𝟙 (F.obj (f j)) = 𝟙 (F.obj b.pt) ≫ F.map (b.π j)
        simp))
    isColimit := IsColimit.ofIsoColimit
      ((IsColimit.precomposeInvEquiv (Discrete.compNatIsoDiscrete _ _) _).symm
        (isColimitOfPreserves F hb.isColimit))
      (Cocone.ext (Iso.refl (F.obj b.pt)) (by
        rintro ⟨j⟩
        -- Unfold `Cocone.precompose`, `Functor.mapCocone`, `Bicone.toCocone` and
        -- `Functor.mapBicone`, including their composite discrete endpoints.
        -- `Discrete.compNatIsoDiscrete` contributes identities. Projection rewrites alone
        -- leave these endpoint types opaque, so the identity laws need this conversion.
        change (𝟙 (F.obj (f j)) ≫ F.map (b.ι j)) ≫ 𝟙 (F.obj b.pt) = F.map (b.ι j)
        simp)) }⟩ }

end CategoryTheory.Limits

namespace CategoryTheory.Functor

open Limits

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w'} D] [Preadditive C]
  [Preadditive D] (F : C ⥤ D) [F.Additive]

section Comparison

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w'} D] [HasZeroMorphisms C]
  [HasZeroMorphisms D] (F : C ⥤ D)

section PreservesZeroMorphisms

variable [F.PreservesZeroMorphisms] (X Y : C) [HasBinaryBiproduct X Y]
  [HasBinaryBiproduct (F.obj X) (F.obj Y)]

end PreservesZeroMorphisms

end Comparison

section MapBiprod

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w'} D] [HasZeroMorphisms C]
  [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms] (X Y : C) [HasBinaryBiproduct X Y]
  [PreservesBinaryBiproduct X Y F]

end MapBiprod

section Unipotent

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w'} D] [HasZeroMorphisms C]
  [Preadditive D] [HasBinaryBiproducts D] (F : C ⥤ D) [F.PreservesZeroMorphisms] {X Y : C}
  [HasBinaryBiproduct X Y] [PreservesBinaryBiproduct X Y F]

end Unipotent

section Op

open Opposite

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w'} D] [HasZeroMorphisms C]
  [HasZeroMorphisms D] (F : Cᵒᵖ ⥤ D) (X Y : C) [HasBinaryBiproduct X Y]
  [F.PreservesZeroMorphisms] [PreservesBinaryBiproduct (op X) (op Y) F]

/-- For a functor `F` out of `Cᵒᵖ`, the inverse of the comparison
`F.obj (op (X ⊞ Y)) ≅ F.obj (op X) ⊞ F.obj (op Y)` through `biprod.opIso` is given by the images
of the opposites of the projections. -/
theorem mapIso_biprod_opIso_trans_mapBiprod_inv :
    (F.mapIso (biprod.opIso X Y) ≪≫ F.mapBiprod (op X) (op Y)).inv =
      biprod.desc (F.map (biprod.fst : X ⊞ Y ⟶ X).op) (F.map (biprod.snd : X ⊞ Y ⟶ Y).op) := by
  rw [Iso.trans_inv, Functor.mapIso_inv, Functor.mapBiprod_inv]
  apply biprod.hom_ext'
  · rw [biprod.inl_desc_assoc, ← F.map_comp, biprod.inl_opIso_inv, biprod.inl_desc]
  · rw [biprod.inr_desc_assoc, ← F.map_comp, biprod.inr_opIso_inv, biprod.inr_desc]

variable {X Y} in
/-- For a functor `F` out of `Cᵒᵖ` and maps `f : X ⟶ Z`, `g : Y ⟶ Z`, the lift of `F.map f.op`
and `F.map g.op` followed by the inverse of the comparison
`F.obj (op (X ⊞ Y)) ≅ F.obj (op X) ⊞ F.obj (op Y)` is the image of the opposite of
`biprod.desc f g`. -/
theorem biprod_lift_map_op_comp_mapIso_biprod_opIso_trans_mapBiprod_inv {Z : C} (f : X ⟶ Z)
    (g : Y ⟶ Z) :
    biprod.lift (F.map f.op) (F.map g.op) ≫
        (F.mapIso (biprod.opIso X Y) ≪≫ F.mapBiprod (op X) (op Y)).inv =
      F.map (biprod.desc f g).op := by
  rw [Iso.comp_inv_eq]
  apply biprod.hom_ext <;>
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.mapBiprod_hom, Category.assoc,
      biprod.lift_fst, biprod.lift_snd, ← F.map_comp, biprod.opIso_hom_fst, biprod.opIso_hom_snd,
      ← op_comp, biprod.inl_desc, biprod.inr_desc]

end Op

end CategoryTheory.Functor

namespace CategoryTheory.Limits.CokernelCofork

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {X₁ Y₁ : C} {f₁ : X₁ ⟶ Y₁} {c₁ : CokernelCofork f₁}
  {X₂ Y₂ : C} {f₂ : X₂ ⟶ Y₂} {c₂ : CokernelCofork f₂}
  [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct Y₁ Y₂] [HasBinaryBiproduct c₁.pt c₂.pt]

variable (c₁ c₂) in
/-- Given cokernel coforks `c₁` and `c₂` for `f₁ : X₁ ⟶ Y₁` and `f₂ : X₂ ⟶ Y₂`, this is the
cokernel cofork for `biprod.map f₁ f₂ : X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂` with point `c₁.pt ⊞ c₂.pt`. -/
noncomputable abbrev biprod : CokernelCofork (biprod.map f₁ f₂) :=
  CokernelCofork.ofπ (biprod.map c₁.π c₂.π) (by ext <;> simp)

/-- The biproduct of two colimit cokernel coforks is a colimit: `c₁.pt ⊞ c₂.pt` is the cokernel
of `biprod.map f₁ f₂`. -/
noncomputable def isColimitBiprod (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂) :
    IsColimit (c₁.biprod c₂) :=
  IsColimit.ofπ _ _
    (fun k hk ↦ biprod.desc
      (Cofork.IsColimit.desc hc₁ (biprod.inl ≫ k) (by simpa using biprod.inl ≫= hk))
      (Cofork.IsColimit.desc hc₂ (biprod.inr ≫ k) (by simpa using biprod.inr ≫= hk)))
    (fun k hk ↦ by ext <;> simp)
    (fun k hk m hm ↦ by
      subst hm
      ext
      · exact Cofork.IsColimit.hom_ext hc₁ (by simp)
      · exact Cofork.IsColimit.hom_ext hc₂ (by simp))

end CategoryTheory.Limits.CokernelCofork

namespace CategoryTheory.Limits.Bicone

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {J : Type w} {F : J → C}

end CategoryTheory.Limits.Bicone
