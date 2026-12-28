/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Category/FGModuleCat/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Category.FGModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.RingTheory.Finiteness.Prod

import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Finitely generated modules

This file provides general results about Mathlib's category of finitely generated modules.
Additivity of finite-free rank on biproducts makes dimension a split-additive invariant, which
feeds the Grothendieck-group computation for finite-dimensional vector spaces.

## Main results

* `FGModuleCat.hom_hom_ofHom`: the linear map underlying `FGModuleCat.ofHom f` is `f`, the
  analogue of Mathlib's `ModuleCat.hom_ofHom`.
* `FGModuleCat.forget₂_obj`, `FGModuleCat.forget₂_map`: the forgetful functor to `ModuleCat R`
  takes underlying modules and morphisms.
* `FGModuleCat.forget₂_additive`: the forgetful functor to `ModuleCat R` is additive, over any
  ring.
* `FGModuleCat.finite_comp_forget₂_obj`: the values of a functor to `FGModuleCat R`, composed
  with the forgetful functor, are finitely generated modules.
* `FGModuleCat.hom_hom_add`, `FGModuleCat.hom_hom_smul`: morphisms of finitely generated modules
  add and scale pointwise, the companions of Mathlib's `FGModuleCat.hom_hom_comp` and
  `FGModuleCat.hom_hom_id`.
* `FGModuleCat.braiding_hom_hom_hom`: the braiding of finitely generated modules is the swap
  `TensorProduct.comm` of the tensor product.
* `FGModuleCat.whiskerRight_hom_hom`: right whiskering of finitely generated modules is
  `LinearMap.rTensor`.
* `FGModuleCat.biprodIsoProd`: the biproduct of two finitely generated modules is their product,
  the analogue of Mathlib's `ModuleCat.biprodIsoProd`, with its projection lemmas
  `FGModuleCat.biprodIsoProd_inv_comp_fst` and `FGModuleCat.biprodIsoProd_inv_comp_snd`.
* `FGModuleCat.finrank_biprod`: rank is additive on biproducts of finite free modules.
* The finitely generated modules are closed under finite products and direct summands, and
  `FGModuleCat R` has finite biproducts.
* `FGModuleCat.preservesMonomorphisms_ι`: a monomorphism of `FGModuleCat R` is injective.
* `ModuleCat.isFG_isClosedUnderSubobjects`: over a left Noetherian ring, finitely generated modules
  are closed under subobjects.
* `ModuleCat.isFG_isClosedUnderQuotients`: finitely generated modules are closed under quotients.
* `TauCeti.FGModuleCat.homLinearEquivOfIsScalarTower`: for an algebra `R` over a field `k`,
  morphisms into `FGModuleCat.of R M` are the `R`-linear maps into `M`, `k`-linearly for the
  original `k`-action on `M` rather than the category's restricted scalar action.
* `FGModuleCat.tensorUnitHomLinearEquiv`: morphisms `𝟙_ (FGModuleCat R) ⟶ W` identify `R`-linearly
  with `W` by evaluation at `1`.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe u v w

/-- The inclusion of finitely generated modules into all modules is additive, over any ring.
Mathlib provides this only over a commutative ring. -/
instance _root_.FGModuleCat.forget₂_additive (R : Type u) [Ring R] :
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).Additive :=
  -- The full-subcategory `HasForget₂` instance defines `forget₂` as the inclusion `P.ι`, so the
  -- instance of `(ModuleCat.isFG R).ι` transfers by `inferInstanceAs`.
  inferInstanceAs ((ModuleCat.isFG.{v} R).ι.Additive)

attribute [local instance] HasBinaryBiproducts.of_hasBinaryCoproducts

namespace FGModuleCat

variable (k : Type w) [Field k] {R : Type u} [Ring R] [Algebra k R] {M : Type v}
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]

end FGModuleCat

/-! ### Closure properties of `ModuleCat.isFG` -/

variable (R : Type u) [Ring R]

instance : (ModuleCat.isFG.{v} R).IsClosedUnderIsomorphisms where
  of_iso {M N} e h := by
    have : Module.Finite R M := (ModuleCat.isFG_iff M).mp h
    exact (ModuleCat.isFG_iff N).mpr (Module.Finite.equiv e.toLinearEquiv)

instance : (ModuleCat.isFG.{v} R).ContainsZero where
  exists_zero := ⟨ModuleCat.of R PUnit, ModuleCat.isZero_of_subsingleton _,
    (ModuleCat.isFG_iff _).mpr inferInstance⟩

end TauCeti

namespace FGModuleCat

open CategoryTheory MonoidalCategory

universe u

variable {R : Type u} [CommRing R]

end FGModuleCat
