/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Limits/Shapes/BinaryProducts.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Binary products with a terminal object and base change along projections

Mathlib's `CategoryTheory.Limits.prod.leftUnitor` and `CategoryTheory.Limits.prod.rightUnitor`
identify `⊤_ C ⨯ X` and `X ⨯ ⊤_ C` with `X` for the chosen terminal object `⊤_ C`. This file gives
the same identifications, natural in `X`, for an arbitrary terminal object `T`.

It also gives `CategoryTheory.IsPullback.of_prod_snd_with_id`, the second-factor counterpart of
Mathlib's `CategoryTheory.IsPullback.of_prod_fst_with_id`, and deduces that `(X ⨯ -)` and `(- ⨯ X)`
preserve epimorphisms whenever epimorphisms in `C` are stable under base change.

## Main definitions and results

* `CategoryTheory.Limits.IsTerminal.prodRightUnitor`: the projections `X ⨯ T ⟶ X`, as a natural
  isomorphism `(- ⨯ T) ≅ 𝟭 C`.
* `CategoryTheory.Limits.IsTerminal.prodLeftUnitor`: the projections `T ⨯ X ⟶ X`, as a natural
  isomorphism `(T ⨯ -) ≅ 𝟭 C`.
* `CategoryTheory.IsPullback.of_prod_snd_with_id`: `prod.map (𝟙 X) f` is the base change of `f`
  along `prod.snd : X ⨯ B ⟶ B`.
* `CategoryTheory.Limits.preservesEpimorphisms_prod_functor_obj` and
  `CategoryTheory.Limits.preservesEpimorphisms_prod_functor_flip_obj`: `(X ⨯ -)` and `(- ⨯ X)`
  preserve epimorphisms when epimorphisms are stable under base change.
-/

public section

noncomputable section

universe v u

namespace CategoryTheory.Limits.IsTerminal

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C] {T : C} (hT : IsTerminal T)

/-- For a terminal object `T`, the projections `X ⨯ T ⟶ X` onto the first factor form a natural
isomorphism `(- ⨯ T) ≅ 𝟭 C`. -/
def prodRightUnitor : prod.functor.flip.obj T ≅ 𝟭 C :=
  NatIso.ofComponents (fun X ↦ BinaryFan.rightUnitor hT (limit.isLimit (pair X T)))
    fun f ↦ prod.map_fst f (𝟙 T)

/-- For a terminal object `T`, the projections `T ⨯ X ⟶ X` onto the second factor form a natural
isomorphism `(T ⨯ -) ≅ 𝟭 C`. -/
def prodLeftUnitor : prod.functor.obj T ≅ 𝟭 C :=
  NatIso.ofComponents (fun X ↦ BinaryFan.leftUnitor hT (limit.isLimit (pair T X)))
    fun f ↦ prod.map_snd (𝟙 T) f

end CategoryTheory.Limits.IsTerminal

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

namespace Limits

end Limits

end CategoryTheory
