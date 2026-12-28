/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Sheaves/Cohomology/Restriction.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Equivalence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Over
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import TauCeti.CategoryTheory.Abelian.RightDerived
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.RepresentedBy
public import Mathlib.Topology.Sheaves.Over
public import TauCeti.Topology.Sheaves.Skyscraper

/-!
# Cohomology depends only on the restricted sheaf

The sheaf cohomology `Hⁿ(U, F)` of an abelian sheaf `F` on an open subset `U` of a topological
space `X` is naturally isomorphic to the global cohomology `Hⁿ(U, F|_U)` of its restriction
`U.sheafRestrict.obj F` (`TopologicalSpace.Opens.cohomologyPresheafObjIsoSheafRestrictH`). In
particular, an isomorphism between the restrictions of two abelian sheaves to `U` induces an
isomorphism on their cohomology over `U` (`TopologicalSpace.Opens.cohomologyIsoOfRestrictIso`),
allowing local trivializations and open-subset structure theorems to transport acyclicity without
requiring an isomorphism on the whole space.

The construction uses the localized-site comparison
`CategoryTheory.GrothendieckTopology.cohomologyPresheafEvaluationIsoFunctorOverH` together with site
invariance along `TopologicalSpace.Opens.overEquivalence`.

For module sheaves, native derived restriction commutes with the top and nested opens;
the chosen-resolution formula uses the original module section carriers.
-/

public noncomputable section

open CategoryTheory Limits Opposite

namespace TopologicalSpace.Opens

universe u

variable {X : TopCat.{u}}

/-- The cohomology of an abelian sheaf at an open subset `U` is naturally isomorphic to the global
cohomology of its restriction `U.sheafRestrict.obj F` on the open subspace `U`. -/
def cohomologyPresheafEvaluationIsoSheafRestrictFunctorH (U : Opens X) (n : ℕ) :
    Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) n ⋙
        (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U) ≅
      U.sheafRestrict ⋙ Sheaf.functorH (Opens.grothendieckTopology U) n := by
  let J := Opens.grothendieckTopology X
  let JU := Opens.grothendieckTopology U
  let P := J.overPullback AddCommGrpCat.{u} U
  let E := (U.sheafEquivOver (A := AddCommGrpCat.{u})).functor
  let CU := Sheaf.cohomologyPresheafFunctor JU n ⋙
    (evaluation (Opens U)ᵒᵖ AddCommGrpCat.{u}).obj (op ⊤)
  exact J.cohomologyPresheafEvaluationIsoFunctorOverH U n ≪≫
    Functor.isoWhiskerLeft P
      ((Sheaf.cohomologyPresheafEvaluationIsoFunctorH (J.over U) n
        (isTerminalTop.isTerminalObj U.overEquivalence.inverse)).symm ≪≫
      (TauCeti.CategoryTheory.cohomologyPresheafEvaluationIsoSheafCongr (J.over U) JU
        U.overEquivalence n (⊤ : Opens U)).symm) ≪≫
    (Functor.associator P E CU).symm ≪≫
    Functor.isoWhiskerRight (U.overPullbackSheafEquivOver (A := AddCommGrpCat.{u})) CU ≪≫
    Functor.isoWhiskerLeft U.sheafRestrict
      (Sheaf.cohomologyPresheafEvaluationIsoFunctorH JU n isTerminalTop)

/-- An isomorphism of sheaves after restriction to `U` induces an isomorphism on cohomology
on `U`, in every degree. -/
def cohomologyIsoOfRestrictIso (U : Opens X) {F G : X.Sheaf AddCommGrpCat.{u}}
    (e : U.sheafRestrict.obj F ≅ U.sheafRestrict.obj G) (n : ℕ) :
    Sheaf.H' F n U ≅ Sheaf.H' G n U :=
  (U.cohomologyPresheafEvaluationIsoSheafRestrictFunctorH n).app F ≪≫
    (Sheaf.functorH (Opens.grothendieckTopology U) n).mapIso e ≪≫
    ((U.cohomologyPresheafEvaluationIsoSheafRestrictFunctorH n).app G).symm

end TopologicalSpace.Opens

/-! ### Resolution classes and native derived global-sections restriction -/

open CategoryTheory.Abelian TauCeti.CategoryTheory
namespace TopologicalSpace.Opens

variable {X : TopCat.{u}} (U : Opens X)

open CochainComplex

variable {F : X.Sheaf AddCommGrpCat.{u}}
  (K : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℕ)
  (ι : F ⟶ K.X 0) [Mono ι] (hι : ι ≫ K.d 0 1 = 0)
  (hι' : (ShortComplex.mk ι (K.d 0 1) hι).Exact) (hK : ∀ j, K.ExactAt (j + 1))

end TopologicalSpace.Opens
namespace TopologicalSpace.Opens
variable {X : TopCat.{u}} {R : Type u} [CommRing R]

end TopologicalSpace.Opens

namespace TopologicalSpace.Opens
variable {X : TopCat.{u}} {R : Type u} [CommRing R]

end TopologicalSpace.Opens
namespace TopologicalSpace.Opens
variable {X : TopCat.{u}} {R : Type u} [CommRing R]
variable (U : Opens X)

end TopologicalSpace.Opens
namespace TopologicalSpace.Opens
variable {X : TopCat.{u}} {R : Type u} [CommRing R]

end TopologicalSpace.Opens
namespace TopologicalSpace.Opens
variable {X : TopCat.{u}} {R : Type u} [CommRing R]
variable (U : Opens X)

end TopologicalSpace.Opens

namespace TopologicalSpace.Opens
variable {X : TopCat.{u}} {R : Type u} [CommRing R]
variable (U : Opens X)

end TopologicalSpace.Opens

namespace TopologicalSpace.Opens
variable {X : TopCat.{u}} {R : Type u} [CommRing R] {U V : Opens X}

end TopologicalSpace.Opens
