/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Sites/GlobalSections.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Global sections: additivity, linearity and the terminal restriction

Global sections are additive for abelian coefficients: constant sheaves are additive and
additivity passes to the right adjoint (`CategoryTheory.Sheaf.additive_Γ`). The canonical
identification with sections at a terminal object is the actual global-section restriction map,
with its inverse cancellation formula.

For a linear category `A` of coefficients, the category of `A`-valued sheaves on a site is linear,
as a full subcategory of the linear category of presheaves. On a site with a terminal object `T`,
the global sections functor `Sheaf.Γ` is isomorphic to evaluation at `T`
(`CategoryTheory.Sheaf.ΓNatIsoSheafSections`), so it is linear
(`CategoryTheory.Sheaf.linear_Γ`). For sheaves of `R`-modules this says that the `R`-module
structure on global sections is the one induced by the scalar endomorphisms of the sheaf, and it
makes the right derived functors of global sections `R`-linear.
-/

public noncomputable section

open CategoryTheory Limits Opposite

universe u v u' v'

namespace CategoryTheory.Sheaf
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (A : Type u') [Category.{v'} A]
/-- Global sections with abelian coefficients are additive by the constant-sheaf adjunction. -/
instance additive_Γ [Abelian A] [HasSheafify J A] [HasGlobalSectionsFunctor J A] :
    (Γ J A).Additive :=
  (constantSheafΓAdj J A).right_adjoint_additive
end CategoryTheory.Sheaf

namespace CategoryTheory.Sheaf
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (A : Type u') [Category.{v'} A] [HasWeakSheafify J A] [HasTerminal C]

end CategoryTheory.Sheaf

namespace CategoryTheory
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (A : Type u') [Category.{v'} A] [Preadditive A]

end CategoryTheory

namespace CategoryTheory.Sheaf

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) (R : Type*) [Semiring R]
  (A : Type*) [Category* A] [Preadditive A] [Linear R A] [HasWeakSheafify J A] [HasTerminal C]

/-- On a site with a terminal object, the global sections functor is linear. -/
instance linear_Γ : (Γ J A).Linear R where
  map_smul {F G} f a := by
    let e := ΓNatIsoSheafSections J A terminalIsTerminal
    -- scalar multiplication of sheaf morphisms is that of the underlying presheaf morphisms
    have h : (a • f).hom = a • f.hom :=
      (sheafToPresheaf J A).map_smul a f
    rw [← cancel_mono (e.hom.app G), e.hom.naturality, Linear.smul_comp, e.hom.naturality]
    simp [h, NatTrans.app_smul, Linear.comp_smul]

end CategoryTheory.Sheaf
