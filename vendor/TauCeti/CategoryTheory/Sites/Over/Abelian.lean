/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Sites/Over/Abelian.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Sites.Abelian
public import TauCeti.CategoryTheory.Sites.Abelian.LocallySurjective
public import TauCeti.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Sites.Over.Extension

/-!
# Restriction of abelian sheaves to a localized site

Restriction of abelian sheaves to `J.over U` preserves finite colimits, since epimorphisms of
abelian sheaves are locally surjective, and preserves injective objects, since its left adjoint is
exact. Its additivity comes from `TauCeti.CategoryTheory.Sites.Continuous`. The description of the
left adjoint as the sheafified coproduct extension
(`TauCeti.CategoryTheory.Over.sheafPullbackIsoPresheafExtension`) and its exactness
(`TauCeti.CategoryTheory.Over.preservesFiniteLimits_sheafPullback`) are in
`TauCeti.CategoryTheory.Sites.Over.Extension`.
-/

public section

open CategoryTheory Limits

universe u v

namespace CategoryTheory.GrothendieckTopology

/-- Restriction of abelian sheaves to a localized site preserves finite colimits: it preserves
finite limits and epimorphisms, since epimorphisms are locally surjective. -/
instance preservesFiniteColimits_overPullback {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (U : C)
    [HasSheafify J AddCommGrpCat.{v}] [HasSheafify (J.over U) AddCommGrpCat.{v}] :
    PreservesFiniteColimits (J.overPullback AddCommGrpCat.{v} U) := by
  have : (J.overPullback AddCommGrpCat.{v} U).PreservesEpimorphisms :=
    ⟨fun φ _ ↦ by
      have := Sheaf.isLocallySurjective_of_epi_addCommGrp φ
      infer_instance⟩
  have := Functor.preservesHomology_of_preservesEpis_and_kernels
    (J.overPullback AddCommGrpCat.{v} U)
  exact Functor.preservesFiniteColimits_of_preservesHomology _

end CategoryTheory.GrothendieckTopology
