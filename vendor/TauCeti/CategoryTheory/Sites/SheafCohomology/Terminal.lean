/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Sites/SheafCohomology/Terminal.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Sheaf cohomology at a terminal object

Mathlib carries two accounts of the cohomology of an abelian sheaf `F` on a site `(C, J)`:

* `CategoryTheory.Sheaf.H F n`, the `Ext`-groups from the constant sheaf `ℤ`, which is the
  cohomology of the site as a whole;
* `CategoryTheory.Sheaf.H' F n X`, the `Ext`-groups from the sheafification of the free abelian
  presheaf on `yoneda.obj X`, which is the cohomology of the object `X`.

They agree when `X` is a terminal object, and this file supplies that comparison. The abstract
Mayer-Vietoris sequence of `Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris` is stated
in terms of `Sheaf.H'`, so the comparison is what lets a covering of the whole site compute
`Sheaf.H`. The source comparison identifies the free generator with the constant section one,
as characterized by `Limits.IsTerminal.freeYonedaSheafSectionsEquiv_inv_comp`. This makes the
terminal-object comparison compatible with inverse image on sheaf cohomology.

## Main declarations

* `TauCeti.CategoryTheory.extFunctorObjIsoFunctorH`: Mathlib's sheaf cohomology functor
  `Sheaf.functorH` as the functor `Extⁿ(ℤ, -)` out of the constant integral sheaf;
* `CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH`: the comparison as a natural
  isomorphism in the coefficient sheaf;
* `CategoryTheory.Sheaf.cohomologyPresheafObjIsoH`: its specialization
  `Hⁿ(T, F) ≅ Hⁿ(F)` at a terminal object `T`, as an isomorphism of abelian groups;
* `CategoryTheory.Sheaf.subsingleton_H_iff_subsingleton_H'`: in particular, the cohomology of
  the site vanishes in some degree exactly when that of a terminal object does;
* `CategoryTheory.Sheaf.H.equiv₀_cohomologyPresheafObjIsoH_hom_apply`: in degree `0` the
  comparison is the identity on sections over `T`.

Terminal-object comparisons identify the native section restriction and cohomology maps.
-/

public section

open CategoryTheory Limits Opposite

universe w v u

namespace TauCeti

namespace CategoryTheory

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}

noncomputable section

variable [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- Mathlib's sheaf cohomology functor `Sheaf.functorH J n` is the functor `Extⁿ(ℤ, -)` out of
the constant integral sheaf: the components are identities, and `Sheaf.H.map` is postcomposition
of `Ext` classes. -/
def extFunctorObjIsoFunctorH (n : ℕ) :
    (_root_.CategoryTheory.Abelian.extFunctor n).obj
        (op ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))) ≅
      _root_.CategoryTheory.Sheaf.functorH J n :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    ext x
    exact (_root_.CategoryTheory.Sheaf.H.map_apply f x).symm)

end

end CategoryTheory

end TauCeti

namespace CategoryTheory.Limits.IsTerminal

open TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}]

private noncomputable def constantIntegersCorepresentableBy {T : C} (hT : IsTerminal T) :
    ((sheafSections J AddCommGrpCat.{v}).obj (Opposite.op T) ⋙
      forget AddCommGrpCat).CorepresentableBy
      ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))) :=
  ((constantSheafAdj J AddCommGrpCat.{v} hT).corepresentableBy _).ofIso
    (Functor.isoWhiskerLeft _ AddCommGrpCat.coyonedaObjIsoForget)

/-- The free abelian sheaf on a terminal object is the constant sheaf of integers. -/
noncomputable def freeYonedaSheafIsoConstant {T : C} (hT : IsTerminal T) :
    (freeYonedaSheafFunctor J).obj T ≅
      (constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)) :=
  (freeYonedaSheafCorepresentableBy J T).uniqueUpToIso
    (constantIntegersCorepresentableBy hT)

end CategoryTheory.Limits.IsTerminal

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

variable (J) in
/-- At a terminal object `T`, the cohomology presheaf evaluated at `T` is the cohomology of the
site, naturally in the coefficient sheaf. -/
noncomputable def cohomologyPresheafEvaluationIsoFunctorH (n : ℕ) {T : C} (hT : IsTerminal T) :
    cohomologyPresheafFunctor J n ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op T) ≅
      functorH J n :=
  (Abelian.extFunctor n).mapIso
      hT.freeYonedaSheafIsoConstant.symm.op ≪≫
    TauCeti.CategoryTheory.extFunctorObjIsoFunctorH n

end CategoryTheory.Sheaf

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]

end CategoryTheory.Sheaf

/-! ### Terminal comparison and its actual global-sections component -/

universe u' v'
open TauCeti.CategoryTheory CategoryTheory.Abelian

namespace CategoryTheory.Limits.IsTerminal
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{v}]

end CategoryTheory.Limits.IsTerminal

namespace CategoryTheory.Sheaf
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{v}]

end CategoryTheory.Sheaf
