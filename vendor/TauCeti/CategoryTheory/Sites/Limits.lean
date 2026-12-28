/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Sites/Limits.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Limits and the functor induced on sheaves

If a functor `F : A ⥤ B` preserves limits of shape `K`, then so does the induced functor
`sheafCompose J F : Sheaf J A ⥤ Sheaf J B`
(`CategoryTheory.Sheaf.preservesLimitsOfShape_sheafCompose`), since limits of sheaves are computed
on the underlying presheaves (Mathlib's `CategoryTheory.Sites.Limits`).

Sheafifying sectionwise composition also preserves finite limits when the coefficient functor
does (`CategoryTheory.Sheaf.preservesFiniteLimits_composeAndSheafify`), and so does the constant
sheaf functor when sheafification is left exact
(`CategoryTheory.Sheaf.preservesFiniteLimits_constantSheaf`). The constant sheaf functor
preserves all colimits (`CategoryTheory.Sheaf.preservesColimitsOfSize_constantSheaf`).

For sheaves of types, the sections of a binary product `F ⨯ G` over `W` are pairs of sections:
any sections `a` of `F` and `b` of `G` over `W` are the projections of a section of `F ⨯ G`
(`CategoryTheory.Sheaf.exists_fst_eq_snd_eq`). On such pairs of sections, a tensor product of
morphisms, the braiding and the associator of the cartesian monoidal structure act componentwise
(`CategoryTheory.Sheaf.tensorHom_hom_app_apply`, `CategoryTheory.Sheaf.braiding_hom_app_apply`,
`CategoryTheory.Sheaf.associator_hom_app_apply`). For sheaves of abelian groups, the sections of the
point of a limit fan over `U` are the families of sections of the factors over `U`, through the
projections of the fan (`CategoryTheory.Sheaf.fanSectionsAddEquiv`).
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

universe w w' w'' t

namespace CategoryTheory.Sheaf

variable {C : Type*} [Category* C] (J : GrothendieckTopology C)

/-- If `F` preserves limits of shape `K`, then so does the induced functor on sheaves, since limits
of sheaves are computed on the underlying presheaves. -/
instance preservesLimitsOfShape_sheafCompose {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) [J.HasSheafCompose F] (K : Type*) [Category* K] [HasLimitsOfShape K A]
    [PreservesLimitsOfShape K F] :
    PreservesLimitsOfShape K (sheafCompose J F) := by
  -- `sheafCompose J F` is defined as `ObjectProperty.lift` of the composite
  -- `sheafToPresheaf J A ⋙ (whiskeringRight _ _ _).obj F`, so composing it with
  -- `sheafToPresheaf J B` gives that composite definitionally, as in Mathlib's
  -- `CategoryTheory.Sites.Whiskering`.
  have : PreservesLimitsOfShape K (sheafCompose J F ⋙ sheafToPresheaf J B) :=
    inferInstanceAs
      (PreservesLimitsOfShape K (sheafToPresheaf J A ⋙ (Functor.whiskeringRight _ _ _).obj F))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf J B)

section CartesianSections

variable {J} {F F' K K' L : Sheaf J (Type w)}

end CartesianSections

section fanSections

variable {J} {I : Type w} {A : I → Sheaf J AddCommGrpCat.{max w t}} {c : Fan A}

end fanSections

end CategoryTheory.Sheaf
