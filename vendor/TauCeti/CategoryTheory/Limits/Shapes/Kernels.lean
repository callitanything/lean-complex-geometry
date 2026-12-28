/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Limits/Shapes/Kernels.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.Tactic.Abel

/-!
# Colimits commute with cokernels

Let `α : F ⟶ G` and `π : G ⟶ H` be natural transformations of diagrams `J ⥤ D` such that each
component `π j` is a cokernel of `α j`.  If `F` and `G` have colimit cocones, then a cocone on `H`
whose apex is the cokernel of the map induced by `α` on the colimits is itself a colimit cocone
(`TauCeti.isColimitOfIsColimitCokernelCofork`).  No existence of colimits or cokernels in `D` is
assumed: all the relevant cocones and coforks are given.  This is the special case of
`TauCeti.isColimitOfIsColimitCofork` for coequalizers with the zero morphism.

This is how a quotient construction, such as relative chains as the quotient of the chains of a
space by those of a subspace, inherits a colimit description from the two objects it is formed
from.

Applying `Hom(W, -)` to a kernel or `Hom(-, W)` to a cokernel gives an exact pair of functions.

A functor preserves the kernel of `g` as soon as it preserves the kernel of `f` and a commutative
square from `f` to `g` induces isomorphisms on kernels before and after applying the functor
(`CategoryTheory.Limits.isIso_kernelComparison_of_isIso_kernel_map`); the two kernel comparison
maps are then isomorphic as arrows (`CategoryTheory.Limits.kernelComparisonArrowIso`).

In a preadditive category, a morphism of arrows that is a homotopy equivalence induces isomorphisms
of kernels and of cokernels (`CategoryTheory.Limits.kernel.mapIsoOfHomotopy`,
`CategoryTheory.Limits.cokernel.mapIsoOfHomotopy`).

The file also records that the square of a cokernel against a zero object is a pushout
(`CategoryTheory.IsPushout.of_isColimit_cokernelCofork`), and that so is the square comparing the
cokernels of `i` and of `i ≫ j` (`CategoryTheory.IsPushout.of_isColimit_cokernelCofork_comp`).
-/

public section

open CategoryTheory Limits

universe v₁ v₂ u₁ u₂

namespace TauCeti

variable {J : Type u₁} [Category.{v₁} J] {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]
  {F G H : J ⥤ D} {α : F ⟶ G} {π : G ⟶ H} {w : ∀ j, α.app j ≫ π.app j = 0}
  {cF : Cocone F} {cG : Cocone G} {cH : Cocone H} {f : cF.pt ⟶ cG.pt} {p : cG.pt ⟶ cH.pt}
  {wp : f ≫ p = 0}

/-- **Colimits commute with cokernels.**  Let `π j` be a cokernel of `α j` for every `j`, let `cF`
and `cG` be colimit cocones, and let `f` and `p` be maps of apexes compatible with `α` and `π`.
If `p` is a cokernel of `f`, then `cH` is a colimit cocone. -/
def isColimitOfIsColimitCokernelCofork (hπ : ∀ j, IsColimit (CokernelCofork.ofπ _ (w j)))
    (hF : IsColimit cF) (hG : IsColimit cG)
    (hf : ∀ j, cF.ι.app j ≫ f = α.app j ≫ cG.ι.app j)
    (hp : ∀ j, cG.ι.app j ≫ p = π.app j ≫ cH.ι.app j)
    (hcok : IsColimit (CokernelCofork.ofπ p wp)) : IsColimit cH :=
  isColimitOfIsColimitCofork (β := 0) (g := 0) hπ hF hG hf (fun _ ↦ by simp) hp hcok

end TauCeti

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

section ArrowIso

variable {D : Type*} [Category* D] [HasZeroMorphisms D] (G : C ⥤ D) [G.PreservesZeroMorphisms]
  {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') [HasKernel f] [HasKernel (G.map f)] [HasKernel g]
  [HasKernel (G.map g)] (p : X ⟶ X') (q : Y ⟶ Y') (hpq : f ≫ q = p ≫ g)
  [IsIso (kernel.map f g p q hpq)]
  [IsIso (kernel.map (G.map f) (G.map g) (G.map p) (G.map q)
    ((G.map_comp f q).symm.trans ((congrArg G.map hpq).trans (G.map_comp p g))))]

end ArrowIso

end CategoryTheory.Limits

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C] {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}
  {p : A ⟶ A'} {q : B ⟶ B'} {p' : A' ⟶ A} {q' : B' ⟶ B}

end CategoryTheory.Limits

namespace CategoryTheory.IsPushout

open Limits

end CategoryTheory.IsPushout
