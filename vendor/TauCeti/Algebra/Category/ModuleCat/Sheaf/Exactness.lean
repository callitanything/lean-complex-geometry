/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Category/ModuleCat/Sheaf/Exactness.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.EpiMono
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

/-!
# Forgetting and extending scalars for sheaves of modules

Let `R` be a sheaf of rings on a site `(C, J)`. Mathlib's `SheafOfModules.toSheaf R` sends a
sheaf of `R`-modules to its underlying abelian sheaf, and knows that this functor preserves and
reflects finite limits. This file supplies the missing half: it preserves every shape of colimits
that abelian groups have, in particular finite colimits, hence carries short exact sequences of
sheaves of modules to short exact sequences of abelian sheaves.

For module-valued sheaves, extension of scalars is Mathlib's `Sheaf.composeAndSheafify`
applied to `ModuleCat.extendScalars`. It is a left adjoint by `Sheaf.adjunction`, and for
a flat coefficient map it also preserves finite limits, hence is exact. The flatness input is
Mathlib's `ModuleCat.preservesFiniteLimits_extendScalars_of_flat`; inclusion of sheaves,
sectionwise composition and sheafification then preserve the required finite limits.

## Main declarations

* `TauCeti.SheafOfModules.preservesColimitsOfShape_toSheaf`: `SheafOfModules.toSheaf`
  preserves colimits of any shape that exists in `AddCommGrpCat`;
* `TauCeti.SheafOfModules.preservesFiniteColimits_toSheaf`: `SheafOfModules.toSheaf` preserves
  finite colimits;
* `TauCeti.SheafOfModules.shortExact_map_toSheaf`: a short exact sequence of sheaves of modules
  stays short exact after forgetting the module structures.
* `CategoryTheory.Sheaf.mem_ker_sheafCompose_forget₂_map_iff`: a section of a sheaf of
  `R`-modules restricts to zero exactly when it does in the underlying abelian sheaf;
* `CategoryTheory.Sheaf.preservesEpimorphisms_sheafCompose_forget₂_moduleCat` and
  `CategoryTheory.Sheaf.shortExact_map_sheafCompose_forget₂_moduleCat`: the same statement for
  sheaves with values in `ModuleCat R` over a fixed ring `R`, whose underlying abelian sheaf is
  obtained by applying `forget₂ (ModuleCat R) AddCommGrpCat` sectionwise.
* `CategoryTheory.Sheaf.preservesHomology_sheafCompose_forget₂_moduleCat`: forgetting the module
  structures sectionwise preserves homology, so it commutes with the homology of complexes of
  sheaves of `R`-modules.
* `CategoryTheory.Sheaf.preservesFiniteLimits_sheafCompose_forget₂_moduleCat` and
  `CategoryTheory.Sheaf.preservesFiniteColimits_sheafCompose_forget₂_moduleCat`: this sectionwise
  forgetful functor is exact, so it induces maps on `Ext` groups.
* `RingHom.preservesFiniteLimits_composeAndSheafify_extendScalars_of_flat` and
  `RingHom.shortExact_map_composeAndSheafify_extendScalars_of_flat`: sheafifying sectionwise
  scalar extension preserves finite limits and short exact sequences when the coefficient
  map is flat.

## Implementation notes

The sheafification of presheaves of modules is left adjoint to a fully faithful functor, and
composing it with `SheafOfModules.toSheaf` gives `PresheafOfModules.toPresheaf ⋙ presheafToSheaf`,
which preserves colimits because colimits of presheaves of modules are computed sectionwise and
`presheafToSheaf` is a left adjoint. `Adjunction.preservesColimitsOfShape_iff` transfers this
to `SheafOfModules.toSheaf`.

For sheaves with values in `ModuleCat R`, forgetting the module structure sectionwise is
`sheafCompose J (forget₂ (ModuleCat R) AddCommGrpCat)`. It preserves the limits that compute
kernels and monomorphisms, and it preserves epimorphisms because a morphism of sheaves is an
epimorphism exactly when it is locally surjective, a condition on underlying sets of sections.

Exactness of `SheafOfModules.toSheaf` is what makes the cohomology of a sheaf of modules, which
is defined through the underlying abelian sheaf, fit into a long exact sequence.
-/

public section

open CategoryTheory Limits

universe w w' v v' u u'

noncomputable section

section SheafOfModules

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

namespace TauCeti

namespace SheafOfModules

open _root_.SheafOfModules

section

variable [HasWeakSheafify J AddCommGrpCat.{v}]

end

end SheafOfModules

end TauCeti

end SheafOfModules

namespace CategoryTheory.Sheaf

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type v} [Ring R]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]

end

variable {C : Type v} [Category.{v} C] {J : GrothendieckTopology C} {R : Type v} [Ring R]

/-- Forgetting the module structures of sheaves of `R`-modules sectionwise preserves
epimorphisms: both epimorphisms of sheaves of modules and of abelian sheaves are the locally
surjective morphisms. -/
instance preservesEpimorphisms_sheafCompose_forget₂_moduleCat :
    (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).PreservesEpimorphisms where
  preserves g _ := by
    have : IsLocallySurjective g := (isLocallySurjective_iff_epi' (φ := g)).2 inferInstance
    -- the sections and the maps on sections are the same before and after forgetting
    have : IsLocallySurjective
        ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map g) :=
      ⟨fun s ↦ Presheaf.imageSieve_mem J g.hom s⟩
    infer_instance

/-- Forgetting the module structures of a short exact sequence of sheaves of `R`-modules
sectionwise leaves a short exact sequence of abelian sheaves. -/
theorem shortExact_map_sheafCompose_forget₂_moduleCat
    {S : ShortComplex (Sheaf J (ModuleCat.{v} R))} (hS : S.ShortExact) :
    (S.map (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}))).ShortExact :=
  have := hS.mono_f
  have := hS.epi_g
  { exact := hS.exact.map_of_mono_of_preservesKernel _ hS.mono_f inferInstance
    mono_f := inferInstanceAs (Mono ((sheafCompose J _).map S.f))
    epi_g := inferInstanceAs (Epi ((sheafCompose J _).map S.g)) }

/-- Forgetting the module structures of sheaves of `R`-modules sectionwise preserves homology: it
is additive and preserves kernels and epimorphisms. -/
instance preservesHomology_sheafCompose_forget₂_moduleCat :
    (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

end CategoryTheory.Sheaf

namespace RingHom

variable {C : Type u} [Category.{w} C] {J : GrothendieckTopology C}
  {R S : Type v} [CommRing R] [CommRing S]

end RingHom

end

namespace TauCeti.SheafOfModules

end TauCeti.SheafOfModules
