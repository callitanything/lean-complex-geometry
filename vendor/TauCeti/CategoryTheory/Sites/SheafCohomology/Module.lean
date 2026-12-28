/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Sites/SheafCohomology/Module.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Abelian
import TauCeti.Algebra.Homology.Ext.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Representable

/-!
# Free sheaves of modules on objects of a site and relative `Ext`

Let `R` be a commutative ring and `(C, J)` a site. For an object `U` of `C`, the free sheaf of
`R`-modules `R_U` is the sheafification of the presheaf `W ↦ R[Hom(W, U)]`, the free `R`-module on
the representable presheaf. It corepresents the sections over `U`: morphisms `R_U ⟶ F` to a sheaf of
`R`-modules are `R`-linearly the sections `F(U)`, naturally in `U` and in `F`.

For a morphism `i : U ⟶ V` the *relative free sheaf* `R_{V,U}` is the cokernel of `R_U ⟶ R_V`.
Morphisms `R_{V,U} ⟶ F` are the sections of `F` over `V` whose restriction along `i` vanishes, and
when `i` is a monomorphism `0 ⟶ R_U ⟶ R_V ⟶ R_{V,U} ⟶ 0` is short exact. Thus the `R`-modules
`Extⁿ(R_{V,U}, F)` are the relative cohomology of `F` with coefficients in sheaves of `R`-modules,
whose degree-zero part is the module of sections over `V` restricting to zero along `i`.

These are the `R`-linear counterparts of the free abelian sheaves
`TauCeti.CategoryTheory.freeYonedaSheafFunctor` and of the relative free abelian sheaves
`TauCeti.CategoryTheory.relativeFreeYonedaSheaf`. On the site of open subsets of a topological
space, with `i` the inclusion `W ∖ S ⟶ W` for a closed subset `S`, they give cohomology with
supports in `S` for sheaves of `R`-modules; this is developed in
`TauCeti.Topology.Sheaves.SupportedCohomology.Module`.

## Main declarations

* `TauCeti.CategoryTheory.freeModuleYonedaSheafFunctor J R`: the functor `U ↦ R_U`;
* `TauCeti.CategoryTheory.freeModuleYonedaSheafSectionsEquiv`: the `R`-linear equivalence
  `(R_U ⟶ F) ≃ₗ[R] F(U)`, natural in `F` (`freeModuleYonedaSheafSectionsEquiv_naturality_right`)
  and in `U` (`freeModuleYonedaSheafSectionsEquiv_naturality_left`);
* `TauCeti.CategoryTheory.mono_freeModuleYonedaSheafFunctor_map`: a monomorphism of the site
  induces a monomorphism of free module sheaves;
* `TauCeti.CategoryTheory.relativeFreeModuleYonedaSheaf J R i`: the relative free sheaf
  `R_{V,U}`, with `relativeFreeModuleYonedaSheafHomEquiv`, the `R`-linear equivalence between
  morphisms `R_{V,U} ⟶ F` and sections of `F` over `V` restricting to zero along `i`;
* `TauCeti.CategoryTheory.relativeFreeModuleYonedaSequence_shortExact`: the sequence
  `0 ⟶ R_U ⟶ R_V ⟶ R_{V,U} ⟶ 0` is short exact for a monomorphism `i`;
* `TauCeti.CategoryTheory.relativeFreeModuleYonedaSheafMap`: the map `R_{V',U'} ⟶ R_{V,U}` induced
  by a commutative square, and `TauCeti.CategoryTheory.isIso_relativeFreeModuleYonedaSheafMap_iff`,
  its Yoneda criterion for being an isomorphism in terms of sections restricting to zero;
* `TauCeti.CategoryTheory.relativeFreeModuleYonedaExtZeroEquiv`: the `R`-linear identification of
  `Ext⁰(R_{V,U}, F)` with the sections of `F` over `V` restricting to zero along `i`.

## Implementation notes

`R_U` is built from Mathlib's free-forgetful adjunction `ModuleCat.adj R` and the sheafification
adjunction, exactly as the free abelian sheaf is built from `AddCommGrpCat.adj`. Mathlib's
`CategoryTheory.Sheaf.freeYoneda J U (ModuleCat.of R R)` is isomorphic to `R_U`, but it is neither
functorial in `U` nor equipped with the `R`-linear universal property, both of which the relative
construction uses.

## References

* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
* M. Kashiwara and P. Schapira, *Sheaves on Manifolds*, §2.6.
-/

public section

open CategoryTheory Limits Opposite Abelian

universe w v u

namespace TauCeti

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (R : Type v) [CommRing R]
  [HasSheafify J (ModuleCat.{v} R)]

noncomputable section

/-- The free sheaf of `R`-modules `R_U` on an object `U` of the site: the sheafification of the free
`R`-module presheaf on `yoneda.obj U`, functorial in `U`. -/
def freeModuleYonedaSheafFunctor : C ⥤ Sheaf J (ModuleCat.{v} R) :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free R) ⋙
    presheafToSheaf J (ModuleCat.{v} R)

/-- Morphisms from the free sheaf of `R`-modules on `U` to a sheaf of `R`-modules `F` are
`R`-linearly equivalent to the sections of `F` over `U`. -/
def freeModuleYonedaSheafSectionsEquiv (U : C) (F : Sheaf J (ModuleCat.{v} R)) :
    ((freeModuleYonedaSheafFunctor J R).obj U ⟶ F) ≃ₗ[R] F.obj.obj (op U) where
  toEquiv := ((sheafificationAdjunction J (ModuleCat.{v} R)).homEquiv _ _).trans <|
    ((Adjunction.whiskerRight Cᵒᵖ (ModuleCat.adj R)).homEquiv _ _).trans yonedaEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def freeModuleYonedaSheafSectionsFormula (U : C) (F : Sheaf J (ModuleCat.{v} R))
    (f : (freeModuleYonedaSheafFunctor J R).obj U ⟶ F) : F.obj.obj (op U) :=
  yonedaEquiv
    ((Adjunction.whiskerRight Cᵒᵖ (ModuleCat.adj R)).homEquiv _ _
      ((sheafificationAdjunction J (ModuleCat.{v} R)).homEquiv _ _ f))

private lemma freeModuleYonedaSheafSectionsEquiv_apply (U : C) (F : Sheaf J (ModuleCat.{v} R))
    (f : (freeModuleYonedaSheafFunctor J R).obj U ⟶ F) :
    freeModuleYonedaSheafSectionsEquiv J R U F f = freeModuleYonedaSheafSectionsFormula J R U F f :=
  (rfl)

/-- The equivalence `freeModuleYonedaSheafSectionsEquiv` is natural in the object of the site:
precomposing with the map induced by `i : U ⟶ V` is restricting sections along `i`. -/
lemma freeModuleYonedaSheafSectionsEquiv_naturality_left {U V : C} (i : U ⟶ V)
    (F : Sheaf J (ModuleCat.{v} R)) (f : (freeModuleYonedaSheafFunctor J R).obj V ⟶ F) :
    freeModuleYonedaSheafSectionsEquiv J R U F ((freeModuleYonedaSheafFunctor J R).map i ≫ f) =
      F.obj.map i.op (freeModuleYonedaSheafSectionsEquiv J R V F f) := by
  rw [freeModuleYonedaSheafSectionsEquiv_apply, freeModuleYonedaSheafSectionsEquiv_apply]
  dsimp only [freeModuleYonedaSheafSectionsFormula, freeModuleYonedaSheafFunctor,
    Functor.comp_obj, Functor.comp_map] at f ⊢
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left]
  exact (yonedaEquiv_naturality _ _).symm

/-- A monomorphism of site objects induces a monomorphism between the corresponding free sheaves of
`R`-modules. -/
instance mono_freeModuleYonedaSheafFunctor_map {U V : C} (i : U ⟶ V) [Mono i] :
    Mono ((freeModuleYonedaSheafFunctor J R).map i) := by
  dsimp only [freeModuleYonedaSheafFunctor, Functor.comp_map]
  let φ := ((Functor.whiskeringRight Cᵒᵖ (Type v) (ModuleCat.{v} R)).obj
      (ModuleCat.free R)).map (yoneda.map i)
  -- each component of `φ` is `Finsupp.mapDomain` along the injective postcomposition with `i`
  have (W : Cᵒᵖ) : Mono (φ.app W) := (ModuleCat.mono_iff_injective _).2 <|
    Finsupp.mapDomain_injective fun _ _ h ↦ (cancel_mono i).1 h
  have : Mono φ := NatTrans.mono_of_mono_app φ
  exact Functor.map_mono _ φ

/-! ### The relative free sheaf -/

section map

variable {U' V' U V : C} (i' : U' ⟶ V') (i : U ⟶ V) (a : U' ⟶ U) (b : V' ⟶ V)
  (w : i' ≫ b = a ≫ i)

end map

/-! ### Relative `Ext` in degree zero -/

variable [HasExt.{w} (Sheaf J (ModuleCat.{v} R))]

end

end CategoryTheory

end TauCeti
