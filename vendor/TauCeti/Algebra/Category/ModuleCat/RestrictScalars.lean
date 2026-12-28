/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Category/ModuleCat/RestrictScalars.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Semilinear maps, finite generation and projectivity under restriction of scalars

Restriction of scalars along a ring homomorphism `f : R →+* S` keeps the underlying abelian
group of a module and only changes which ring acts on it. This file records when the two
finiteness properties defining `K₀(proj R)` and `G₀(mod R)` survive it. It also restricts a
semilinear map along compatible coefficient maps to a linear map, or a linear equivalence
when the original map is bijective.

* Along a **surjective** ring homomorphism, finite generation is preserved and reflected: every
  scalar of `S` is the image of a scalar of `R`, so the `S`-span and the `R`-span of a set
  coincide. For the same reason every `R`-linear map between such modules is `S`-linear, so
  restriction of scalars is full.
* Along a ring homomorphism making `S` a **finitely generated** `R`-module, finite generation is
  preserved and reflected, so restriction of scalars is a functor between the categories of
  finitely generated modules.
* Along a ring homomorphism making `S` a **projective** `R`-module, projectivity is preserved: a
  projective `S`-module is a direct summand of a free `S`-module, which is projective over `R`.
* Along a ring **isomorphism**, projectivity is preserved and reflected: the identity of the
  module is then a semilinear equivalence between the two module structures.

Restriction of scalars along `f : B →+* A` keeps the underlying abelian group of an `A`-module `Z`
and lets `b` act as `f b`. So an additive isomorphism `g : Z ≃ W` onto a `B`-module `W` with
`g (f b • z) = b • g z` is an isomorphism of `B`-modules from the restricted module to `W`. Along a
surjective homomorphism of `R`-algebras `σ : Γ → Γ'`, restriction of scalars does not change which
additive endomorphisms of a `Γ'`-module are linear, so it keeps the endomorphism algebra.

The API is dot notation on the ring homomorphism, respectively the ring isomorphism: use
`f.finite_restrictScalars_iff hf M` and `e.projective_restrictScalars_iff M`.

## Main definitions

* `ModuleCat.restrictScalarsLinearMap`: a semilinear map viewed linearly after
  restriction along compatible coefficient homomorphisms.
* `ModuleCat.restrictScalarsLinearEquivOfBijective`: a bijective semilinear map viewed as a
  linear equivalence after restriction along compatible coefficient homomorphisms.
* `RingHom.restrictScalarsSemilinearMap`: the identity of a module, as a semilinear map from its
  restriction of scalars.
* `RingEquiv.restrictScalarsSemilinearEquiv`: the identity of a module, as a semilinear
  equivalence from its restriction of scalars along a ring isomorphism.
* `RingHom.finiteModulesRestrictScalars`: restriction of scalars along a finite ring
  homomorphism, as a functor between the categories of finitely generated modules.
* `RingHom.finiteModulesRestrictScalarsCompιIso`: the underlying module of an image under
  `RingHom.finiteModulesRestrictScalars` is the restriction of scalars, naturally in the module.
* `ModuleCat.uliftUnitToRestrictScalars`: the `R`-linear map `ULift R → S`, `x ↦ f x.down`, into
  the restriction of scalars of `S` along `f : R →+* S`, and `ModuleCat.unitToRestrictScalars`,
  the map `R → S`, `x ↦ f x`.
* `ModuleCat.isScalarTower_restrictScalars_algebraMap`: the actions of `R` and `S` on the
  restriction of scalars of an `S`-module along `algebraMap R S` form a scalar tower.
* `ModuleCat.restrictScalarsAlgebraMapIso`: restricting the scalars of an `S`-module along
  `algebraMap R S` gives back its compatible `R`-module structure.
* `ModuleCat.restrictScalarsOpOpIso`: restricting scalars along `A ≃+* Aᵐᵒᵖᵐᵒᵖ` carries the
  `Aᵐᵒᵖᵐᵒᵖ`-module `Aᵐᵒᵖ` to the regular module `A`.
* `RingHom.restrictScalarsIsoOfAddEquiv`: an equivariant additive isomorphism, as an isomorphism
  out of a module with restricted scalars.
* `AlgHom.moduleEndRestrictScalarsAlgEquiv`: restriction of scalars along a surjective algebra
  homomorphism keeps the endomorphism algebra.

## Main results

* `RingHom.finite_restrictScalars_iff` and `RingHom.isFG_restrictScalars_iff`: finite generation
  is invariant under restriction of scalars along a surjective ring homomorphism.
* `RingHom.full_restrictScalars`: restriction of scalars along a surjective ring homomorphism is
  full.
* `RingHom.finite_restrictScalars_iff_of_finite`: finite generation is invariant under
  restriction of scalars along a ring homomorphism `f : R →+* S` making `S` a finitely generated
  `R`-module.
* `RingHom.projective_restrictScalars_of_projective`: projectivity is preserved by restriction of
  scalars along a ring homomorphism `f : R →+* S` making `S` a projective `R`-module.
* `RingEquiv.projective_restrictScalars_iff`: projectivity is invariant under restriction of
  scalars along a ring isomorphism.
* `RingHom.exists_restrictScalars_linearEquiv_quotient`: a quotient of the regular module
  remains a quotient of the regular module after restriction along a surjective ring homomorphism.
* `ModuleCat.restrictScalars.smul_eq_zero_of_map_eq_zero`: a scalar killed by `f` acts by zero
  on every module with scalars restricted along `f`.
* `ModuleCat.preservesColimitsOfShape_restrictScalars`: restriction of scalars preserves colimits
  of any shape that exist in `AddCommGrpCat`, with independent ring and module universes.
-/

public section

open CategoryTheory

universe v u u₁ u₂

variable {R : Type u₁} {S : Type u₂} [Ring R] [Ring S]

namespace RingHom

end RingHom

namespace RingEquiv

end RingEquiv

namespace ModuleCat

section SemilinearMap

variable {R₀ : Type*} {S₁ : Type*} {S₂ : Type*} [Ring R₀] [Ring S₁] [Ring S₂]
  (f₁ : R₀ →+* S₁) (f₂ : R₀ →+* S₂) {σ : S₁ →+* S₂}
  {M₁ : ModuleCat.{v} S₁} {M₂ : ModuleCat.{u} S₂}
  (g : M₁ →ₛₗ[σ] M₂) (hσ : ∀ r, σ (f₁ r) = f₂ r)

end SemilinearMap

/-- The `R`-linear map `ULift R → S`, `x ↦ f x.down`, as a morphism to the restriction of scalars
of `S` along `f : R →+* S`. -/
noncomputable def uliftUnitToRestrictScalars {R S : Type v} [Ring R] [Ring S] (f : R →+* S) :
    of R (ULift.{v} R) ⟶ (restrictScalars f).obj (of S S) :=
  ofHom (Y := (restrictScalars f).obj (of S S))
    { toFun x := (f x.down : S)
      -- Addition and the `R`-action on the restriction of scalars are those of `S`.
      map_add' x y := by simp; rfl
      map_smul' r x := by simp; rfl }

@[simp]
lemma uliftUnitToRestrictScalars_apply {R S : Type v} [Ring R] [Ring S] (f : R →+* S)
    (x : ULift.{v} R) :
    uliftUnitToRestrictScalars f x = (f x.down : S) :=
  (rfl)

/-- Restriction of scalars preserves colimits of any shape that exist in `AddCommGrpCat.{v}`,
with no constraint between the ring universes and the module universe `v`. -/
instance preservesColimitsOfShape_restrictScalars
    {J : Type*} [Category* J] [Limits.HasColimitsOfShape J AddCommGrpCat.{v}] (f : R →+* S) :
    Limits.PreservesColimitsOfShape J (restrictScalars.{v} f) :=
  ⟨fun {_} ↦ inferInstance⟩

section Algebra

variable {R : Type u₁} {S : Type u₂} [CommRing R] [Ring S] [Algebra R S]

/-- The restriction of scalars of an `S`-module along `algebraMap R S` is an `R`-module for which
the actions of `R` and `S` form a scalar tower. -/
instance isScalarTower_restrictScalars_algebraMap (N : ModuleCat.{v} S) :
    IsScalarTower R S ((restrictScalars (algebraMap R S)).obj N) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- For an `S`-module `M` whose `R`-module structure factors through `algebraMap R S`,
restricting the scalars of `M` along `algebraMap R S` gives back `M` as an `R`-module. -/
noncomputable def restrictScalarsAlgebraMapIso (M : Type v) [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] :
    (restrictScalars.{v} (algebraMap R S)).obj (of S M) ≅ of R M where
  -- Both carriers are `M` by definition, so each map is the identity function. The `show`s fix
  -- which carrier an element is viewed in: as an element of `M` it has the `S`-module structure
  -- needed by `algebraMap_smul`, while as an element of the restricted module it only has the
  -- restricted `R`-action. Without them, instance synthesis and `rw` see the wrong carrier.
  hom := ConcreteCategory.ofHom
    { toFun := fun m ↦ (show M from m)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r m ↦ by
        rw [restrictScalars.smul_def]
        exact algebraMap_smul S r (show M from m) }
  inv := ConcreteCategory.ofHom
    { toFun := fun m ↦ (show (restrictScalars.{v} (algebraMap R S)).obj (of S M) from m)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r m ↦ by
        rw [RingHom.id_apply, restrictScalars.smul_def]
        exact (algebraMap_smul S r m).symm }

end Algebra

section OpOp

variable (A : Type u) [Ring A]

end OpOp

end ModuleCat

section Iso

/-! ### Isomorphisms and endomorphisms under restriction of scalars -/

namespace RingHom

variable {A : Type u₁} {B : Type u₂} [Ring A] [Ring B] (f : B →+* A) {Z : ModuleCat.{v} A}
  {W : ModuleCat.{v} B} (g : Z ≃+ W) (hg : ∀ (b : B) (z : Z), g (f b • z) = b • g z)

end RingHom

namespace AlgHom

open scoped ModuleCat.Algebra

variable {R : Type*} [CommSemiring R] {Γ Γ' : Type*} [Ring Γ] [Ring Γ'] [Algebra R Γ]
  [Algebra R Γ'] (σ : Γ →ₐ[R] Γ') (hσ : Function.Surjective σ) (W : Type v) [AddCommGroup W]
  [Module Γ' W] [Module R W] [IsScalarTower R Γ' W]

end AlgHom

end Iso
