/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Sheaves/Cohomology/Godement/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Topology.Sheaves.Flasque.Resolution
public import TauCeti.Topology.Sheaves.Godement.Basic

/-!
# Godement sections compute derived global sections

For sheaves of modules over a commutative ring on an arbitrary topological space, the
cohomology of the global sections of the Godement resolution is naturally isomorphic to the
native right derived functors of global sections. The comparison takes values in modules,
not just abelian groups. It is characterized by every map from the Godement resolution to an
injective resolution compatible with the augmentations, so its value does not depend on a
choice of comparison map. In degree `0` it sends the canonical map `Γ(F) ⟶ R⁰Γ(F)` to the
inclusion of global sections into the degree-zero cycles of the Godement sections complex
(`TauCeti.Topology.toRightDerivedZero_app_comp_rightDerivedΓIsoGodement_hom_app`).

The construction uses the native module-valued Godement resolution
`TauCeti.Topology.godementResolution` and the flasque-resolution comparison
`CategoryTheory.Sheaf.rightDerivedΓIsoOfIsFlasque`. The Godement terms need not be injective.
No separation, compactness or nonemptiness hypothesis on the space is needed.

## References

* The Stacks Project, Cohomology of Sheaves, Lemma 20.12.3 (tag 09SY) and
  Lemma 20.30.2 (tag 0FKT).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace

universe u

namespace TauCeti.Topology

variable {X : TopCat.{u}} {R : Type u} [CommRing R]

/-- Native derived global sections are computed by the global sections of the Godement
resolution, naturally in the module sheaf. -/
def rightDerivedΓIsoGodement (n : ℕ) :
    (Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerived n ≅
      godementResolution (ModuleCat.{u} R) X ⋙
        (Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _ ⋙
          HomologicalComplex.homologyFunctor _ _ n :=
  Sheaf.rightDerivedΓIsoOfIsFlasque _ (toGodementResolution (ModuleCat.{u} R) X)
    (isFlasque_godementResolution_obj_X (ModuleCat.{u} R) X) n

end TauCeti.Topology
