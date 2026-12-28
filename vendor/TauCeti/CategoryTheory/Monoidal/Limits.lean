/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Monoidal/Limits.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.ExactColimits

/-!
# Limits and colimits under tensoring

The left and right unitors identify tensoring by the tensor unit on either side with the identity
functor. Thus these functors are equivalences, and in particular preserve, reflect and create all
limits and colimits, without any closedness assumption on the monoidal category. This allows
constructions that require tensoring to preserve coproducts to be used with the unit.

When tensoring with an object `U` on one side preserves a limit `c`, morphisms into the tensor
product of `U` with `c.pt` are determined by their composites with the whiskered legs of `c`;
dually for colimits.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe w w' v u

namespace TauCeti

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- Tensoring on the left with the tensor unit is an equivalence, via
`MonoidalCategory.leftUnitorNatIso`. -/
instance isEquivalence_tensorUnitLeft : (tensorUnitLeft C).IsEquivalence :=
  Functor.isEquivalence_of_iso (leftUnitorNatIso C).symm

end TauCeti

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {J : Type w} [Category.{w'} J] {F : J ⥤ C}

namespace IsLimit

variable {c : Cone F}

end IsLimit

namespace IsColimit

variable {c : Cocone F}

end IsColimit

end CategoryTheory.Limits
