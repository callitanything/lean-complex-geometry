/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Limits/ConcreteCategory/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Limits, filtered colimits and biproducts in concrete categories

The `j`-th coordinate of the image of an element under the map `IsLimit.map c hd α` between limit
cones in a concrete category is the image under `α j` of its `j`-th coordinate
(`CategoryTheory.Limits.IsLimit.map_π_apply`).

Every element of the point of a colimit cocone of a filtered diagram in a concrete category comes
from some stage (Mathlib's `CategoryTheory.Limits.Concrete.isColimit_exists_rep`). Finitely many
elements then come from a common stage, obtained by bounding their stages in the filtered
category.

When the forgetful functor reflects isomorphisms, as for modules, the biproduct `biprod.map f g`
of two morphisms is bijective exactly when both morphisms are.

## Main results

* `CategoryTheory.Limits.IsLimit.map_π_apply`: the elementwise form of
  `CategoryTheory.Limits.IsLimit.map_π`.
* `CategoryTheory.Limits.Concrete.bijective_fan_projections`: a limiting fan identifies its
  elements with families of elements when the forgetful functor preserves the product.
* `CategoryTheory.Limits.Concrete.isColimit_exists_rep_fin`: finitely many elements of the point
  of a colimit cocone of a filtered diagram come from a common stage.
* `CategoryTheory.Limits.Concrete.isColimit_exists_of_rep_eq_fin`: finitely many pairs of elements
  at a stage that become equal in a filtered colimit already become equal at a later stage.
* `CategoryTheory.Limits.Concrete.biprod_map_bijective_iff`: `biprod.map f g` is bijective if and
  only if `f` and `g` are.
-/

public section

open CategoryTheory

universe u

namespace CategoryTheory.Limits.IsLimit

end CategoryTheory.Limits.IsLimit

namespace CategoryTheory.Limits.Concrete

/-- When the forgetful functor reflects isomorphisms, the biproduct `biprod.map f g` of two
morphisms is bijective if and only if both morphisms are. -/
theorem biprod_map_bijective_iff {C : Type*} [Category C]
    {FC : C → C → Type*} {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory C FC] [(forget C).ReflectsIsomorphisms] [HasZeroMorphisms C]
    [HasBinaryBiproducts C] {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    Function.Bijective (biprod.map f g) ↔ Function.Bijective f ∧ Function.Bijective g := by
  simp only [← ConcreteCategory.isIso_iff_bijective]
  exact ⟨fun _ ↦ ⟨isIso_left_of_isIso_biprod_map f g, isIso_right_of_isIso_biprod_map f g⟩,
    fun ⟨_, _⟩ ↦ (biprod.mapIso (asIso f) (asIso g)).isIso_hom⟩

end CategoryTheory.Limits.Concrete
