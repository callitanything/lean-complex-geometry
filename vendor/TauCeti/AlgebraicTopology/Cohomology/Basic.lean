/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Cohomology/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import TauCeti.Algebra.Homology.LinearYoneda
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Singular cochains and singular cohomology

Let `C` be a `k`-linear abelian category with coproducts, and let `R` and `M` be objects of `C`.
The singular cochain complex of a topological space `X` is obtained by applying the contravariant
functor `Hom(-, M)` to the singular chain complex of `X` with coefficients in `R`: in degree `n`
it is the `k`-module of morphisms `Cₙ(X; R) ⟶ M`, and its differential is precomposition with the
singular boundary.  Its cohomology is the singular cohomology of `X`.  A continuous map
`f : X ⟶ Y` induces a cochain map from the cochains of `Y` to those of `X`, precomposition with the
chain map induced by `f`, so singular cohomology is a contravariant functor of the space.

For the usual cohomology of `X` with coefficients in a module `M` over a commutative ring `k`,
take `C := ModuleCat k` and `R := k`: then `Cₙ(X; k)` is the free `k`-module on the singular
`n`-simplices, and a cochain is a `k`-valued, respectively `M`-valued, function on them.

## Main declarations

* `SSet.cochainComplexMap`: the cochain map induced by a map of simplicial sets.
* `TopCat.singularCochainComplex`: the singular cochain complex of a space.
* `TopCat.singularCochainComplexMap`: the cochain map induced by a continuous map, that of its
  singular simplicial map.
* `TopCat.singularCohomology` and `TopCat.singularCohomologyMap`: singular cohomology and the
  maps induced on it by continuous maps, with `TauCeti.singularCohomologyFunctor` the resulting
  functor `TopCatᵒᵖ ⥤ ModuleCat k`.
* `TopCat.bijective_smul_singularCohomology`: multiplication by a scalar `r` on `Hⁿ(X; R, M)` is
  bijective when `r • 𝟙 M` is an isomorphism, and
  `TopCat.eq_zero_of_isOfFinAddOrder_singularCohomology`: so `Hⁿ(X; R, M)` has no torsion when
  every positive integer acts invertibly on `M`, with
  `TopCat.eq_zero_of_isOfFinAddOrder_singularCohomology_rat` the instance `M = ℚ`. These are the
  singular cases of `ChainComplex.bijective_smul_homology_linearYonedaObj` and
  `ChainComplex.eq_zero_of_isOfFinAddOrder_homology_linearYonedaObj`.
* `TopCat.singularCohomologyChainCoefficientMap` and `TopCat.singularCohomologyChainCoefficientIso`:
  the change of chain coefficients on singular cohomology, contravariantly functorial in the
  coefficient morphism and natural in the space
  (`TopCat.singularCohomologyChainCoefficientMap_naturality`).
* `TopCat.singularCohomologyValueMap` and `TopCat.singularCohomologyValueIso`: the covariant
  change of cochain values on singular cohomology, postcomposition of cochains with a morphism
  `g : M ⟶ M'`, covariantly functorial in `g` and natural in the space
  (`TopCat.singularCohomologyValueMap_naturality`). Along `TauCeti.uliftIntIso : ULift ℤ ≅ ℤ` it
  carries classes with values in `ULift ℤ`, such as Euler and Chern classes, to integral cohomology
  `TopCat.integralCohomology`.
* `SSet.constCochain`: the constant `0`-cochain with value `e : R ⟶ M` on every
  vertex of a simplicial set. `TopCat.constSingularCocycle` is the cocycle it defines
  for a space `X`. For `e` the unit of a ring of coefficients, its class is the unit of the
  cup product. Its class is preserved by pull-back along continuous maps
  (`TopCat.singularCohomologyMap_homologyπ_constSingularCocycle`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial

universe w v u

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  {R : C} {k : Type*} [Ring k] [Linear k C] {M : C}

/-- The map of cochain complexes `Hom(C(Y; R), M) ⟶ Hom(C(X; R), M)` induced by a map
`f : X ⟶ Y` of simplicial sets: precomposition with the chain map induced by `f`. -/
abbrev cochainComplexMap {X Y : SSet.{w}} (f : X ⟶ Y) :
    (Y.chainComplex R).linearYonedaObj k M ⟶ (X.chainComplex R).linearYonedaObj k M :=
  (TauCeti.ChainComplex.linearYonedaFunctor k M).map (chainComplexMap f R).op

/-- The degree-`n` component of the cochain map induced by `f` acts by precomposition with the
degree-`n` component of the induced chain map. -/
@[simp]
lemma cochainComplexMap_f_apply {X Y : SSet.{w}} (f : X ⟶ Y) (n : ℕ)
    (g : ((Y.chainComplex R).linearYonedaObj k M).X n) :
    dsimp% only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier]
    (cochainComplexMap (R := R) (k := k) (M := M) f).f n g = (chainComplexMap f R).f n ≫ g :=
  rfl

@[simp]
lemma cochainComplexMap_id (X : SSet.{w}) :
    cochainComplexMap (R := R) (k := k) (M := M) (𝟙 X) = 𝟙 _ := by
  simp [cochainComplexMap]

@[reassoc]
lemma cochainComplexMap_comp {X Y Z : SSet.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    cochainComplexMap (R := R) (k := k) (M := M) (f ≫ g) =
      cochainComplexMap g ≫ cochainComplexMap f := by
  simp [cochainComplexMap]

end SSet

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- The singular cochain complex of a space `X`: in degree `n`, the `k`-module of morphisms from
the singular `n`-chains of `X` with coefficients in `R` to `M`. -/
abbrev singularCochainComplex (X : TopCat.{w}) : CochainComplex (ModuleCat.{v} k) ℕ :=
  ((toSSet.obj X).chainComplex R).linearYonedaObj k M

variable {R k M}

/-- The cochain map on singular cochains induced by a continuous map `f : X ⟶ Y`: the cochain map
induced by its singular simplicial map, precomposition with the chain map induced by `f`. -/
abbrev singularCochainComplexMap {X Y : TopCat.{w}} (f : X ⟶ Y) :
    Y.singularCochainComplex R k M ⟶ X.singularCochainComplex R k M :=
  SSet.cochainComplexMap (toSSet.map f)

/-- The degree-`n` component of the cochain map induced by `f` acts by precomposition with the
degree-`n` component of the induced singular chain map. -/
@[simp]
lemma singularCochainComplexMap_f_apply {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ)
    (g : (Y.singularCochainComplex R k M).X n) :
    dsimp% only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier]
    (singularCochainComplexMap (R := R) (k := k) (M := M) f).f n g =
      (SSet.chainComplexMap (toSSet.map f) R).f n ≫ g :=
  SSet.cochainComplexMap_f_apply _ n g

@[simp]
lemma singularCochainComplexMap_id (X : TopCat.{w}) :
    singularCochainComplexMap (R := R) (k := k) (M := M) (𝟙 X) = 𝟙 _ := by
  simp [singularCochainComplexMap]

@[reassoc]
lemma singularCochainComplexMap_comp {X Y Z : TopCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singularCochainComplexMap (R := R) (k := k) (M := M) (f ≫ g) =
      singularCochainComplexMap g ≫ singularCochainComplexMap f := by
  simp [singularCochainComplexMap, SSet.cochainComplexMap_comp]

variable (R k M)

/-- The singular cohomology of a space `X` in degree `n`: the cohomology of the complex of
morphisms from the singular chains of `X` with coefficients in `R` to `M`. -/
protected abbrev singularCohomology (X : TopCat.{w}) (n : ℕ) : ModuleCat.{v} k :=
  (X.singularCochainComplex R k M).homology n

variable {R k M}

/-- The map on singular cohomology induced by a continuous map `f : X ⟶ Y`. -/
protected abbrev singularCohomologyMap {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    Y.singularCohomology R k M n ⟶ X.singularCohomology R k M n :=
  HomologicalComplex.homologyMap (singularCochainComplexMap f) n

@[simp]
lemma singularCohomologyMap_id (X : TopCat.{w}) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (𝟙 X) n = 𝟙 _ := by
  simp [TopCat.singularCohomologyMap]

@[reassoc]
lemma singularCohomologyMap_comp {X Y Z : TopCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (f ≫ g) n =
      TopCat.singularCohomologyMap g n ≫ TopCat.singularCohomologyMap f n := by
  simp [TopCat.singularCohomologyMap, singularCochainComplexMap_comp,
    HomologicalComplex.homologyMap_comp]

omit [Linear k C] in
variable (R M) in
/-- Singular cohomology does not depend on how the `k`-linear structure of `C` is presented: along
an equality `L₁ = L₂` of `k`-linear structures, the identification `eqToHom` of the two cohomology
modules commutes with the maps induced by continuous maps. -/
@[elementwise]
lemma singularCohomologyMap_comp_eqToHom (L₁ L₂ : Linear k C) (h : L₁ = L₂) {X Y : TopCat.{w}}
    (f : X ⟶ Y) (n : ℕ) :
    @TopCat.singularCohomologyMap _ _ _ _ R k _ L₁ M X Y f n ≫
        eqToHom (congrArg (fun L : Linear k C ↦
          @TopCat.singularCohomology _ _ _ _ R k _ L M X n) h) =
      eqToHom (congrArg (fun L : Linear k C ↦
          @TopCat.singularCohomology _ _ _ _ R k _ L M Y n) h) ≫
        @TopCat.singularCohomologyMap _ _ _ _ R k _ L₂ M X Y f n := by
  subst h
  simp

end TopCat

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- Singular cohomology in degree `n` as a contravariant functor from topological spaces to
`k`-modules. -/
-- `@[expose]` is mandated by the module system: without it `map` cannot be characterised at
-- all, since the statement that `map f` is `singularCohomologyMap f.unop n` only typechecks once
-- `obj` unfolds, and an exported statement may unfold only exposed definitions.
@[expose, simps]
def singularCohomologyFunctor (n : ℕ) : TopCat.{w}ᵒᵖ ⥤ ModuleCat.{v} k where
  obj X := X.unop.singularCohomology R k M n
  map f := TopCat.singularCohomologyMap f.unop n
  map_comp f g := TopCat.singularCohomologyMap_comp g.unop f.unop n

end TauCeti

namespace TopCat

section Scalar

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C}
  {k : Type*} [CommRing k] [Linear k C] {M : C}

end Scalar

section ChainCoefficients

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R R' R'' : C}

/-- The map `Hⁿ(X; R, M) ⟶ Hⁿ(X; R', M)` induced by a morphism `f : R' ⟶ R` of chain coefficients:
precomposition with the induced map of singular chains `C(X; R') ⟶ C(X; R)`. -/
abbrev singularCohomologyChainCoefficientMap (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C]
    (M : C) (f : R' ⟶ R) (n : ℕ) :
    X.singularCohomology R k M n ⟶ X.singularCohomology R' k M n :=
  HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k M).map
    (((SSet.chainComplexFunctor C).map f).app (toSSet.obj X)).op) n

@[simp]
lemma singularCohomologyChainCoefficientMap_id (X : TopCat.{w}) (k : Type*) [Ring k]
    [Linear k C] (M : C) (n : ℕ) :
    X.singularCohomologyChainCoefficientMap k M (𝟙 R) n = 𝟙 _ := by
  simp only [singularCohomologyChainCoefficientMap, CategoryTheory.Functor.map_id,
    NatTrans.id_app, op_id]
  exact HomologicalComplex.homologyMap_id _ _

end ChainCoefficients

section ValueCoefficients

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R M M' M'' : C}

/-- The map `Hⁿ(X; R, M) ⟶ Hⁿ(X; R, M')` induced by a morphism `g : M ⟶ M'` of cochain values:
postcomposition of singular cochains with `g`. -/
abbrev singularCohomologyValueMap (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C]
    (g : M ⟶ M') (n : ℕ) :
    X.singularCohomology R k M n ⟶ X.singularCohomology R k M' n :=
  HomologicalComplex.homologyMap (((toSSet.obj X).chainComplex R).linearYonedaObjMap k g) n

@[reassoc]
lemma singularCohomologyValueMap_comp (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C]
    (g : M ⟶ M') (g' : M' ⟶ M'') (n : ℕ) :
    X.singularCohomologyValueMap (R := R) k (g ≫ g') n =
      X.singularCohomologyValueMap k g n ≫ X.singularCohomologyValueMap k g' n := by
  simp only [singularCohomologyValueMap, ChainComplex.linearYonedaObjMap_comp]
  exact HomologicalComplex.homologyMap_comp _ _ _

/-- The change of cochain values commutes with the maps induced by continuous maps. -/
@[reassoc]
lemma singularCohomologyValueMap_naturality {X Y : TopCat.{w}} (f : X ⟶ Y) (k : Type*) [Ring k]
    [Linear k C] (g : M ⟶ M') (n : ℕ) :
    TopCat.singularCohomologyMap f n ≫ X.singularCohomologyValueMap (R := R) k g n =
      Y.singularCohomologyValueMap k g n ≫ TopCat.singularCohomologyMap f n := by
  have h := ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
    (SSet.chainComplexMap (toSSet.map f) R) g
  exact (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n) h.symm).trans
      (HomologicalComplex.homologyMap_comp _ _ _))

/-- The change of cochain values commutes with the maps induced by continuous maps, evaluated at a
class. -/
lemma singularCohomologyValueMap_singularCohomologyMap_apply {X Y : TopCat.{w}} (f : X ⟶ Y)
    (k : Type*) [Ring k] [Linear k C] (g : M ⟶ M') (n : ℕ) (c : Y.singularCohomology R k M n) :
    X.singularCohomologyValueMap k g n (TopCat.singularCohomologyMap f n c) =
      TopCat.singularCohomologyMap f n (Y.singularCohomologyValueMap k g n c) :=
  ConcreteCategory.congr_hom (singularCohomologyValueMap_naturality f k g n) c

/-- The isomorphism `Hⁿ(X; R, M) ≅ Hⁿ(X; R, M')` induced by an isomorphism `e : M ≅ M'` of cochain
values, with underlying map `TopCat.singularCohomologyValueMap`. -/
def singularCohomologyValueIso (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C] (e : M ≅ M')
    (n : ℕ) : X.singularCohomology R k M n ≅ X.singularCohomology R k M' n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    ((((toSSet.obj X).chainComplex R).linearYonedaObjFunctor k).mapIso e)

@[simp]
lemma singularCohomologyValueIso_hom (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C]
    (e : M ≅ M') (n : ℕ) :
    (X.singularCohomologyValueIso (R := R) k e n).hom = X.singularCohomologyValueMap k e.hom n :=
  (rfl)

end ValueCoefficients

end TopCat

namespace SSet

section ConstCochain

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] {R M : C}

end ConstCochain

end SSet

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R M : C}

end TopCat
