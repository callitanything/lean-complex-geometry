/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/GradedObject/Monoidal.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.Algebra.Order.Antidiag.Prod

/-!
# Exactness and reindexing for tensor products of graded objects

The tensor product of two graded objects `X` and `Y` has the coproduct of the `X i ⊗ Y j` with
`i + j = n` in degree `n` (`CategoryTheory.GradedObject.Monoidal.tensorObj`).  This file records
facts about these coproducts which are used to compare homology of tensor products of complexes.

* The map of coproducts over the fibres of a map induced by a morphism of graded objects is a
  map of colimits of discrete diagrams (`CategoryTheory.GradedObject.mapMap_eq_colimMap`).
* A family of monomorphisms induces a monomorphism on coproducts over the fibres of a map, when
  colimits of that shape preserve monomorphisms (`CategoryTheory.GradedObject.mono_mapMap`), and
  a family of epimorphisms induces an epimorphism (`CategoryTheory.GradedObject.epi_mapMap`).
  When these coproducts are exact, a family of exact sequences induces an exact sequence
  (`CategoryTheory.GradedObject.exact_mapMap`), and likewise a family of short exact sequences
  induces a short exact sequence (`CategoryTheory.GradedObject.shortExact_mapMap`).  In particular
  the tensor product of morphisms of graded objects is a monomorphism in a degree whose
  coproducts preserve monomorphisms as soon as each summand is
  (`CategoryTheory.GradedObject.Monoidal.mono_tensorHom`), for instance in a degree with finitely
  many summands, or for graded modules.  Tensoring with an identity is the map of coproducts
  induced by the whiskerings (`CategoryTheory.GradedObject.Monoidal.id_tensorHom_eq_mapMap`), so
  these facts apply to it.
* The inclusion of a summand `X i ⊗ Y j` into the tensor product is a split monomorphism in a
  category with zero morphisms (`CategoryTheory.GradedObject.Monoidal.isSplitMono_ιTensorObj`).
  It is an isomorphism when one factor vanishes outside a single degree
  (`CategoryTheory.GradedObject.Monoidal.isIso_ιTensorObj_of_isZero_right`,
  `CategoryTheory.GradedObject.Monoidal.isIso_ιTensorObj_of_isZero_left`), and the tensor
  product vanishes in a degree when one factor vanishes in every degree contributing to it
  (`CategoryTheory.GradedObject.Monoidal.isZero_tensorObj_of_isZero_right`,
  `CategoryTheory.GradedObject.Monoidal.isZero_tensorObj_of_isZero_left`). For any bifunctor
  `F`, `CategoryTheory.GradedObject.mapBifunctorMapObj` vanishes in a degree all of whose summands
  vanish (`CategoryTheory.GradedObject.isZero_mapBifunctorMapObj`), and the inclusion of a summand
  is an isomorphism when the other summands of its degree vanish
  (`CategoryTheory.GradedObject.isIso_ιMapBifunctorMapObj_of_isZero`).
* If `Y` vanishes in the degrees which are not of the form `q + 1`, for instance in degree `0` for
  graded objects indexed by `ℕ`, then the summands of `X ⊗ Y` in degree `m + 1` are those of `X`
  tensored with `Y` shifted down by one, in degree `m`
  (`CategoryTheory.GradedObject.Monoidal.tensorObjSuccIso`), and symmetrically for `X` when the
  indices commute (`CategoryTheory.GradedObject.Monoidal.succTensorObjIso`).  This identifies the
  degree shift of a connecting morphism between tensor products.
* For graded objects indexed by a type with an addition and antidiagonals, such as `ℕ`, the
  coproduct over `i + j = n` defining `CategoryTheory.GradedObject.mapBifunctorMapObj` is the
  biproduct indexed by `Finset.antidiagonal n`
  (`CategoryTheory.GradedObject.mapBifunctorMapObjIsoBiproduct`), and so is the tensor product in
  degree `n` (`CategoryTheory.GradedObject.Monoidal.tensorObjIsoBiproduct`).
* For graded objects indexed by an additive commutative group, such as `ℤ`, the coproduct over
  `p + q = m` defining `CategoryTheory.GradedObject.mapBifunctorMapObj` for `X` and `Y` reindexed
  by `p ↦ -p` is the coproduct over `a + b = n` for `X` and `Y`, when `m + n = 0`
  (`CategoryTheory.GradedObject.mapBifunctorMapObjNegIso`).
* For graded objects indexed by an additive group, tensoring with a graded object which is the
  tensor unit in every degree gives, in each degree, the coproduct of all the terms of the other
  factor (`CategoryTheory.GradedObject.Monoidal.tensorObjIsoSigmaOfIsoTensorUnit`). If it is the
  tensor unit in the degrees satisfying a predicate `S` and zero in the others, the tensor product
  in degree `n` is the coproduct of the terms `Y q` with `S (n - q)`
  (`CategoryTheory.GradedObject.Monoidal.tensorObjIsoSigmaOfIsoTensorUnitOfIsZero`).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.GradedObject

variable {I J C : Type*} [Category* C]

/-- The map of coproducts over the fibre of `p : I → J` over `j` induced by a morphism of graded
objects is the map of colimits of the corresponding discrete diagrams. -/
lemma mapMap_eq_colimMap {X Y : GradedObject I C} (φ : X ⟶ Y) (p : I → J) [X.HasMap p]
    [Y.HasMap p] (j : J) :
    mapMap φ p j = colimMap (Discrete.natTrans fun i ↦ φ i.as.val :
      Discrete.functor (X.mapObjFun p j) ⟶ Discrete.functor (Y.mapObjFun p j)) := by
  refine mapObj_ext _ _ _ _ fun i hi ↦ ?_
  rw [ι_mapMap]
  -- `ιMapObj` is the colimit inclusion `Sigma.ι` of the discrete diagram `mapObjFun`
  exact (ι_colimMap (Discrete.natTrans fun i ↦ φ i.as.val :
    Discrete.functor (X.mapObjFun p j) ⟶ Discrete.functor (Y.mapObjFun p j)) ⟨⟨i, hi⟩⟩).symm

/-- A morphism of graded objects which is a monomorphism in each degree induces a monomorphism on
the coproducts over the fibre of `p : I → J` over `j`, when colimits of that shape preserve
monomorphisms. -/
lemma mono_mapMap {X Y : GradedObject I C} (φ : X ⟶ Y) (p : I → J) [X.HasMap p]
    [Y.HasMap p] (j : J) [HasColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    [(colim : (Discrete (p ⁻¹' {j}) ⥤ C) ⥤ C).PreservesMonomorphisms]
    [hφ : ∀ i, Mono (φ i)] : Mono (mapMap φ p j) := by
  let α : Discrete.functor (X.mapObjFun p j) ⟶ Discrete.functor (Y.mapObjFun p j) :=
    Discrete.natTrans fun i ↦ φ i.as.val
  have : ∀ i, Mono (α.app i) := fun i ↦ inferInstanceAs (Mono (φ i.as.val))
  have : Mono α := NatTrans.mono_of_mono_app _
  rw [mapMap_eq_colimMap, ← colim_map]
  exact CategoryTheory.Functor.map_mono colim α

/-- A morphism of graded objects which is an epimorphism in each degree induces an epimorphism on
the coproducts over the fibre of `p : I → J` over `j`. -/
lemma epi_mapMap {X Y : GradedObject I C} (φ : X ⟶ Y) (p : I → J) [X.HasMap p]
    [Y.HasMap p] (j : J) [∀ i, Epi (φ i)] : Epi (mapMap φ p j) where
  left_cancellation g₁ g₂ h := mapObj_ext _ _ _ _ fun i hi ↦ by
    rw [← cancel_epi (φ i), ← ι_mapMap_assoc φ p i j hi, h, ι_mapMap_assoc]

/-- A short complex of graded objects which is exact in each degree induces an exact sequence on
the coproducts over the fibre of `p : I → J` over `j`, when coproducts of that shape are exact. -/
lemma exact_mapMap [Abelian C] (S : ShortComplex (GradedObject I C)) (p : I → J)
    [S.X₁.HasMap p] [S.X₂.HasMap p] [S.X₃.HasMap p] (j : J)
    [HasColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    [HasExactColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (hS : ∀ i, (ShortComplex.mk (S.f i) (S.g i) (congr_fun S.zero i)).Exact) :
    (ShortComplex.mk (mapMap S.f p j) (mapMap S.g p j) (by
      rw [← Pi.comp_apply, ← mapMap_comp, S.zero]; ext; simp)).Exact := by
  -- the coproducts over the fibre are the colimits of the corresponding discrete diagrams, and
  -- `colim` is exact
  let T : ShortComplex (Discrete (p ⁻¹' {j}) ⥤ C) :=
    ShortComplex.mk (X₁ := Discrete.functor (S.X₁.mapObjFun p j))
      (X₂ := Discrete.functor (S.X₂.mapObjFun p j)) (X₃ := Discrete.functor (S.X₃.mapObjFun p j))
      (Discrete.natTrans fun i ↦ S.f i.as.val) (Discrete.natTrans fun i ↦ S.g i.as.val)
      (by ext i; exact congr_fun S.zero i.as.val)
  have hT : T.Exact := by
    have hP : JointlyReflectIsomorphisms fun i : Discrete (p ⁻¹' {j}) ↦ (evaluation _ C).obj i :=
      ⟨fun f h ↦ have : ∀ i, IsIso (f.app i) := h; NatIso.isIso_of_isIso_app f⟩
    rw [hP.exact_iff]
    exact fun i ↦ hS i.as.val
  exact colim.exact_mapShortComplex hT (colimit.isColimit _) (colimit.isColimit _)
    (colimit.isColimit _) (mapMap S.f p j) (mapMap S.g p j)
    (fun i ↦ ι_mapMap S.f p i.as.val j i.as.property) (fun i ↦ ι_mapMap S.g p i.as.val j
        i.as.property)

/-- A short complex of graded objects which is short exact in each degree induces a short exact
sequence on the coproducts over the fibre of `p : I → J` over `j`, when coproducts of that shape
are exact. -/
lemma shortExact_mapMap [Abelian C] (S : ShortComplex (GradedObject I C)) (p : I → J)
    [S.X₁.HasMap p] [S.X₂.HasMap p] [S.X₃.HasMap p] (j : J)
    [HasColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    [HasExactColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (hS : ∀ i, (ShortComplex.mk (S.f i) (S.g i) (congr_fun S.zero i)).ShortExact) :
    (ShortComplex.mk (mapMap S.f p j) (mapMap S.g p j) (by
      rw [← Pi.comp_apply, ← mapMap_comp, S.zero]; ext; simp)).ShortExact :=
  have (i : I) : Mono (S.f i) := (hS i).mono_f
  have (i : I) : Epi (S.g i) := (hS i).epi_g
  { exact := exact_mapMap S p j fun i ↦ (hS i).exact
    mono_f := mono_mapMap S.f p j
    epi_g := epi_mapMap S.g p j }

section Single

variable {I J K : Type*} {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  [HasZeroMorphisms C₃] (F : C₁ ⥤ C₂ ⥤ C₃) (r : I × J → K) (X : GradedObject I C₁)
  (Y : GradedObject J C₂) [HasMap (((mapBifunctor F I J).obj X).obj Y) r]

end Single

namespace Monoidal

section SuccRight

variable [AddRightCancelMonoid I] [One I] [HasZeroMorphisms C] [MonoidalCategory C]
  (X Y : GradedObject I C) [HasTensor X (fun q ↦ Y (q + 1))]

variable [∀ p, (tensorLeft (X p)).PreservesZeroMorphisms]
  (hY : ∀ q, (∀ q', q' + 1 ≠ q) → IsZero (Y q)) [HasTensor X Y] (m : I)

end SuccRight

section SuccLeft

variable [AddCancelCommMonoid I] [One I] [HasZeroMorphisms C] [MonoidalCategory C]
  (X Y : GradedObject I C) [HasTensor (fun p ↦ X (p + 1)) Y]

variable [∀ q, (tensorRight (Y q)).PreservesZeroMorphisms]
  (hX : ∀ p, (∀ p', p' + 1 ≠ p) → IsZero (X p)) [HasTensor X Y] (m : I)

end SuccLeft

end Monoidal

section EqToHom

variable {I J K : Type*} {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  (F : C₁ ⥤ C₂ ⥤ C₃) (r : I × J → K) (X : GradedObject I C₁) (Y : GradedObject J C₂)
  [HasMap (((mapBifunctor F I J).obj X).obj Y) r]

end EqToHom

section Antidiagonal

/-! ### Graded objects indexed by a type with antidiagonals as finite biproducts -/

variable {I : Type*} [Add I] [Finset.HasAntidiagonal I]
  {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃] [HasZeroMorphisms C₃]
  (F : C₁ ⥤ C₂ ⥤ C₃) (X : GradedObject I C₁) (Y : GradedObject I C₂)
  [HasMap (((mapBifunctor F I I).obj X).obj Y) (fun x ↦ x.1 + x.2)] (n : I)
  [HasBiproduct fun x : Finset.antidiagonal n ↦ (F.obj (X x.val.1)).obj (Y x.val.2)]

end Antidiagonal

section Neg

/-! ### Reindexing by negation -/

variable {I : Type*} [AddCommGroup I]
  {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  (F : C₁ ⥤ C₂ ⥤ C₃) (X : GradedObject I C₁) (Y : GradedObject I C₂)
  [HasMap (((mapBifunctor F I I).obj X).obj Y) (fun x ↦ x.1 + x.2)]
  [HasMap (((mapBifunctor F I I).obj (fun p ↦ X (-p))).obj (fun q ↦ Y (-q)))
    (fun x ↦ x.1 + x.2)]
  {m n : I} (h : m + n = 0)

end Neg

namespace Monoidal

section Antidiagonal

variable {I : Type*} [AddMonoid I] [Finset.HasAntidiagonal I] [MonoidalCategory C]
  [HasZeroMorphisms C] (X Y : GradedObject I C) [HasTensor X Y] (n : I)
  [HasBiproduct fun x : Finset.antidiagonal n ↦ X x.val.1 ⊗ Y x.val.2]

end Antidiagonal

section TensorUnit

variable [AddGroup I] [MonoidalCategory C] (X Y : GradedObject I C) [HasTensor X Y]
  [HasCoproduct Y]

end TensorUnit

section TensorUnitOfIsZero

variable [AddGroup I] [MonoidalCategory C] [HasZeroMorphisms C] (X Y : GradedObject I C)
  [HasTensor X Y] [∀ q, (tensorRight (Y q)).PreservesZeroMorphisms] (S : I → Prop)
  [DecidablePred S] (n : I) [HasCoproduct fun q : {q // S (n - q)} ↦ Y q]

end TensorUnitOfIsZero

end Monoidal

end CategoryTheory.GradedObject
