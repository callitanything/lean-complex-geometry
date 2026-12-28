/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/ObjectProperty/Kernels.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Full subcategories closed under kernels or cokernels

Let `C` be a category with zero morphisms, and let `P : ObjectProperty C`. If `P` is
closed under kernels (or under cokernels), then `P` is closed under isomorphisms
(`CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_of_isClosedUnderKernels`,
`CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_of_isClosedUnderCokernels`), since any
isomorphic object is a kernel (resp. cokernel) of a zero morphism.

When `C` is preadditive with a zero object and finite products and `P` contains zero and is closed
under finite products, closure under kernels implies that `P.ι : P.FullSubcategory ⥤ C` preserves
finite limits; dually, closure under cokernels implies that `P.ι` preserves finite colimits. Thus
finite limits and colimits in the full subcategory are computed in `C`. In particular, when `C` is
abelian and `P` is closed under kernels, cokernels and finite products, `P.ι` is exact for
Mathlib's inherited abelian structure on `P.FullSubcategory`
(`Mathlib.CategoryTheory.Abelian.Subcategory`).

These combine Mathlib's preservation of kernels and cokernels by `P.ι`
(`ObjectProperty.preservesKernels_ι`, `ObjectProperty.preservesCokernels_ι`) with the fact that an
additive functor preserving kernels (cokernels) preserves finite limits (colimits),
`Functor.preservesFiniteLimits_of_preservesKernels`.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

section IsClosedUnderIsomorphisms

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (P : ObjectProperty C)

/-- A property of objects closed under cokernels is closed under isomorphisms: if `X` lies
in `P` and `e : X ≅ Y`, then `Y` is a cokernel of the zero morphism `X ⟶ X` via `e.hom`. -/
instance (priority := 100) isClosedUnderIsomorphisms_of_isClosedUnderCokernels
    [P.IsClosedUnderCokernels] : P.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX :=
    P.prop_of_isColimit_cokernelCofork
      (IsCokernel.cokernelIso (0 : X ⟶ X) e.hom (CokernelCofork.IsColimit.ofId (0 : X ⟶ X) rfl) e
        (by simp))
      hX hX

end IsClosedUnderIsomorphisms

section ExactInclusion

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasFiniteProducts C]
  (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderFiniteProducts]

end ExactInclusion

end CategoryTheory.ObjectProperty
