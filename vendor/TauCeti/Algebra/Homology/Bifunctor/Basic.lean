/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/
-- Modified copy of TauCeti/Algebra/Homology/Bifunctor/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Homology.Bifunctor

/-!
# Functoriality of bifunctor totalizations

Basic functoriality and zero-preservation laws for Mathlib's bifunctor totalization
`HomologicalComplex.mapBifunctorMap` and `CategoryTheory.Functor.map₂HomologicalComplex`.

Fixing a left complex needs totalizations only for that complex and the right arguments.
`CategoryTheory.Functor.mapBifunctorLeft` and `CategoryTheory.Functor.mapBifunctorLeftMap` package
this fixed-left functoriality using Mathlib's pairwise totalization. When all totalizations exist,
`mapBifunctorLeft` agrees with the left component of Mathlib's totalized bifunctor
`map₂HomologicalComplex`, which preserves zero morphisms in both variables.

All constructions use Joël Riou's Mathlib bifunctor totalization in
`Mathlib.Algebra.Homology.Bifunctor` and `Mathlib.Algebra.Homology.TotalComplex`.
-/

public section
noncomputable section

open CategoryTheory Limits

variable {C₁ C₂ D I₁ I₂ J : Type*} [Category* C₁] [Category* C₂] [Category* D]
  {c₁ : ComplexShape I₁} [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).PreservesZeroMorphisms]

namespace HomologicalComplex

variable {c₂ : ComplexShape I₂} (c : ComplexShape J) [DecidableEq J] [TotalComplexShape c₁ c₂ c]

/-- `mapBifunctorMap` is compatible with composition in both variables simultaneously. -/
@[reassoc]
lemma mapBifunctorMap_comp {K₁ L₁ M₁ : HomologicalComplex C₁ c₁}
    {K₂ L₂ M₂ : HomologicalComplex C₂ c₂} [HasMapBifunctor K₁ K₂ F c]
    [HasMapBifunctor L₁ L₂ F c] [HasMapBifunctor M₁ M₂ F c]
    (f₁ : K₁ ⟶ L₁) (g₁ : L₁ ⟶ M₁) (f₂ : K₂ ⟶ L₂) (g₂ : L₂ ⟶ M₂) :
    mapBifunctorMap (f₁ ≫ g₁) (f₂ ≫ g₂) F c =
      mapBifunctorMap f₁ f₂ F c ≫ mapBifunctorMap g₁ g₂ F c := by
  ext
  simp [NatTrans.naturality_assoc]

/-- Totalization sends a zero morphism in the left argument to zero. -/
@[simp]
theorem mapBifunctorMap_zero_left (K L : HomologicalComplex C₁ c₁)
    {N N' : HomologicalComplex C₂ c₂} (g : N ⟶ N')
    [HasMapBifunctor K N F c] [HasMapBifunctor L N' F c] :
    mapBifunctorMap (0 : K ⟶ L) g F c = 0 := by
  ext
  simp

/-- Totalization sends a zero morphism in the right argument to zero. -/
@[simp]
theorem mapBifunctorMap_zero_right {K L : HomologicalComplex C₁ c₁} (f : K ⟶ L)
    (N N' : HomologicalComplex C₂ c₂)
    [HasMapBifunctor K N F c] [HasMapBifunctor L N' F c] :
    mapBifunctorMap f (0 : N ⟶ N') F c = 0 := by
  ext
  simp

end HomologicalComplex

namespace CategoryTheory.Functor

open HomologicalComplex

variable (c₂ : ComplexShape I₂) (c : ComplexShape J) [DecidableEq J] [TotalComplexShape c₁ c₂ c]

variable [∀ (K : HomologicalComplex C₁ c₁) (N : HomologicalComplex C₂ c₂),
  HasMapBifunctor K N F c]

end CategoryTheory.Functor
