/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Monoidal/Preadditive.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Linear.Int
public import TauCeti.CategoryTheory.Monoidal.Limits

/-!
# Negatives, differences and integer multiples in a monoidal preadditive category

In a monoidal preadditive category the whiskerings are additive, so they commute with negatives,
differences and natural and integer multiples of morphisms (Mathlib's `Functor.map_neg`,
`Functor.map_sub`, `Functor.map_nsmul` and `Functor.map_zsmul` for `tensorLeft` and
`tensorRight`); hence so does the tensor product of morphisms in each variable.  Mathlib's
`CategoryTheory.MonoidalPreadditive` records the additivity (and `CategoryTheory.MonoidalLinear`
the compatibility with scalars of a chosen ring), but not these consequences for the `ℤ`-module
structure every preadditive category carries.  The integer multiples are the signs of the
simplicial boundary and of the Koszul rule, which have to be moved through tensor products of
morphisms.

Consequently, if a natural number `e` kills an object `X`, in the sense that `e • 𝟙 X = 0`, then it
kills `X ⊗ Y` and `Y ⊗ X` (`CategoryTheory.nsmul_id_tensor_eq_zero_of_left` and
`CategoryTheory.nsmul_id_tensor_eq_zero_of_right`).

In particular every monoidal preadditive category is `MonoidalLinear ℤ` for any `ℤ`-linear
structure on it (`CategoryTheory.MonoidalPreadditive.monoidalLinearInt`), since that structure is
unique (`CategoryTheory.Linear.subsingletonInt`) and so is the structure
`CategoryTheory.Linear.preadditiveIntLinear` of a preadditive category.  For a category of modules
such as `ModuleCat ℤ` the latter is the one found by instance search, to which Mathlib's
`MonoidalLinear` instance for its structure as a category of modules does not apply; files working
with integral coefficients install `monoidalLinearInt` as a local instance.  It is not a global
instance, as the simp lemmas of `MonoidalLinear` would then subsume the integer-multiple simp
lemmas above.

Since whiskering is additive, it preserves finite biproducts, so morphisms out of `(⨁ f) ⊗ U` or
`U ⊗ ⨁ f` are determined by their restrictions to the whiskered summands
(`CategoryTheory.Limits.biproduct.hom_ext_whiskerRight` and
`CategoryTheory.Limits.biproduct.hom_ext_whiskerLeft`). Dually, morphisms into `V ⊗ ⨁ f'` are
determined by their whiskered projections, so a morphism `(⨁ f) ⊗ U ⟶ V ⊗ ⨁ f'` is determined by
its components between whiskered summands
(`CategoryTheory.Limits.biproduct.hom_ext_whiskerRight_whiskerLeft`). Such a morphism is the matrix
of its components (`CategoryTheory.Limits.biproduct.ι_whiskerRight_sum_sum_whiskerLeft_π`), and
the components of a composite of two of them, whiskered and composed through `⨁ f'`, are the sums
of the products of their components
(`CategoryTheory.Limits.biproduct.ι_whiskerRight_whiskerRight_whiskerLeft_whiskerLeft_π`).
-/

public section

namespace CategoryTheory

open MonoidalCategory

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- Right whiskering commutes with integer scalar multiplication. -/
@[simp]
lemma zsmul_whiskerRight (n : ℤ) {Y Z : C} (g : Y ⟶ Z) (U : C) : (n • g) ▷ U = n • (g ▷ U) :=
  (tensorRight U).map_zsmul

/-- Left whiskering commutes with integer scalar multiplication. -/
@[simp]
lemma whiskerLeft_zsmul (n : ℤ) (U : C) {Y Z : C} (g : Y ⟶ Z) : U ◁ (n • g) = n • (U ◁ g) :=
  (tensorLeft U).map_zsmul

/-- Tensoring morphisms commutes with integer scalar multiplication in the first variable. -/
@[simp]
lemma zsmul_tensorHom {W X Y Z : C} (m : ℤ) (f : W ⟶ X) (g : Y ⟶ Z) :
    (m • f) ⊗ₘ g = m • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, ← Preadditive.zsmul_comp]
  exact congrArg (· ≫ X ◁ g) ((tensorRight Y).map_zsmul (f := f) (r := m))

/-- Tensoring morphisms commutes with integer scalar multiplication in the second variable. -/
@[simp]
lemma tensorHom_zsmul {W X Y Z : C} (m : ℤ) (f : W ⟶ X) (g : Y ⟶ Z) :
    f ⊗ₘ (m • g) = m • (f ⊗ₘ g) := by
  rw [tensorHom_def', tensorHom_def', ← Preadditive.zsmul_comp]
  exact congrArg (· ≫ f ▷ Z) ((tensorLeft W).map_zsmul (f := g) (r := m))

/-- A monoidal preadditive category is monoidal linear over `ℤ` for any `ℤ`-linear structure on
it, such as the structure `Linear.preadditiveIntLinear` every preadditive category carries: that
structure is unique (`Linear.subsingletonInt`), and whiskering commutes with integer multiples.
Install it with `attribute [local instance]` where needed. -/
lemma MonoidalPreadditive.monoidalLinearInt [Linear ℤ C] : MonoidalLinear ℤ C := by
  obtain rfl := Subsingleton.elim ‹Linear ℤ C› Linear.preadditiveIntLinear
  exact { whiskerLeft_smul X _ _ r f := whiskerLeft_zsmul r X f
          smul_whiskerRight r _ _ f X := zsmul_whiskerRight r f X }

namespace Limits

variable {J : Type*} [Finite J] {f : J → C} [HasBiproduct f]

section Matrix

variable {K L : Type*} [Fintype K] {f' : K → C} {f'' : L → C} [HasBiproduct f']
  [HasBiproduct f'']

end Matrix

end Limits

end CategoryTheory
