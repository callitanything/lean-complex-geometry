/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Limits/FunctorCategory/Shapes/Products.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products

/-!
# Naturality of the evaluation of products and coproducts of functors

Mathlib's `CategoryTheory.Limits.piObjIso F d` identifies the value at `d` of a product of
functors `F j : D ⥤ C` with the product of their values at `d`. This file records that the
isomorphism is natural in `d`: under it, the value of the product on a morphism `g : d ⟶ d'` is the
product of the morphisms `(F j).map g` (`CategoryTheory.Limits.piObjIso_hom_naturality`). For
presheaves this says that the restriction maps of a product are the products of the restriction
maps.

Dually, `CategoryTheory.Limits.sigmaObjIso_hom_naturality` says that under `sigmaObjIso F d` the
value of a coproduct of functors on `g` is the coproduct of the morphisms `(F j).map g`. For
persistence modules this says that the structure maps of a direct sum are the direct sums of the
structure maps.
-/

public section

universe w

namespace CategoryTheory.Limits

/-- Under `piObjIso`, the value of a product of functors on a morphism is the product of their
values on it. -/
@[reassoc]
theorem piObjIso_hom_naturality {C D : Type*} [Category* C] [Category* D] {J : Type w}
    [HasLimitsOfShape (Discrete J) C] (F : J → D ⥤ C) {d d' : D} (g : d ⟶ d') :
    (∏ᶜ F).map g ≫ (piObjIso F d').hom =
      (piObjIso F d).hom ≫ Limits.Pi.map fun j ↦ (F j).map g := by
  ext j
  simp [piObjIso_hom_comp_π]

end CategoryTheory.Limits
