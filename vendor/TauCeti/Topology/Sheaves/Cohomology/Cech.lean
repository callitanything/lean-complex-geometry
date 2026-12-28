/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Sheaves/Cohomology/Cech.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Topology.Sheaves.Cech.Resolution
public import TauCeti.Topology.Sheaves.Cohomology.Godement.Basic

/-!
# Čech cohomology computes derived global sections on compact Hausdorff spaces

For sheaves of modules over a commutative ring `R` on a compact normal space `X`, in particular
on a compact Hausdorff space, the cover-colimit Čech cohomology `Hⁿ(X, F)`
(`TauCeti.Topology.cechCohomology`) is naturally isomorphic, as an `R`-module, to the native right
derived functor `RⁿΓ(F)` of global sections (`TauCeti.Topology.cechCohomologyIsoRightDerivedΓ`).

Both sides are computed by the global sections of the Godement resolution `F ⟶ G•(F)`, whose
terms are flasque: the Čech side by dimension shifting along the long exact Čech sequence
(`TauCeti.Topology.cechCohomologyObjIsoOfIsFlasque`), and the derived side by the
flasque-resolution comparison (`TauCeti.Topology.rightDerivedΓIsoGodement`). The first
identification is natural in the sheaf (`TauCeti.Topology.cechCohomologyIsoGodement`), and the
comparison is the composite of the two (`TauCeti.Topology.cechCohomologyIsoRightDerivedΓ_hom_app`).
In degree `0` it is compatible with the descriptions of both sides by global sections
(`TauCeti.Topology.sectionsIsoCechZero_hom_comp_cechCohomologyIsoRightDerivedΓ_hom_app`).

## Main definitions

* `TauCeti.Topology.cechCohomologyIsoGodement`: `Hⁿ(X, F) ≅ Hⁿ(Γ(G•(F)))`, naturally in `F`.
* `TauCeti.Topology.cechCohomologyIsoRightDerivedΓ`: `Hⁿ(X, F) ≅ RⁿΓ(F)`, naturally in `F`.

## Main results

* `TauCeti.Topology.sectionsIsoCechZero_hom_comp_cechCohomologyIsoRightDerivedΓ_hom_app`: in
  degree `0` the comparison identifies the two normalizations by global sections, the
  identification `Γ(F) ≅ H⁰(X, F)` and the canonical map `Γ(F) ⟶ R⁰Γ(F)`;
* `TauCeti.Topology.cechCohomologyIsoRightDerivedΓ_hom_app_comp_rightDerivedZeroIsoSelf_hom`: the
  same statement through Mathlib's isomorphism `R⁰Γ(F) ≅ Γ(F)`.

## References

* The Stacks Project, Cohomology of Sheaves, Lemma 20.16.2 (tag 09V2) and Lemma 20.30.2
  (tag 0FKT).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace

universe u

namespace TauCeti.Topology

variable {X : TopCat.{u}} [CompactSpace X] [NormalSpace X]

section Ring

variable {R : Type u} [Ring R]

/-- The global sections of the Godement resolution compute cover-colimit Čech cohomology on a
compact normal space, naturally in the sheaf. This is the Čech counterpart of
`TauCeti.Topology.rightDerivedΓIsoGodement`. -/
def cechCohomologyIsoGodement (n : ℕ) :
    sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R) ⋙
        cechCohomology X (ModuleCat.{u} R) n ≅
      godementResolution (ModuleCat.{u} R) X ⋙
        (Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _ ⋙
          HomologicalComplex.homologyFunctor _ _ n :=
  NatIso.ofComponents
    (fun F ↦ cechCohomologyObjIsoOfIsFlasque ((toGodementResolution (ModuleCat.{u} R) X).app F)
      (isFlasque_godementResolution_obj_X (ModuleCat.{u} R) X F) n)
    (fun f ↦ cechCohomologyObjIsoOfIsFlasque_hom_naturality _ _ _
      ((toGodementResolution (ModuleCat.{u} R) X).naturality f).symm _ n)

end Ring

variable {R : Type u} [CommRing R]

/-- **Čech cohomology is derived-functor cohomology on compact Hausdorff spaces.** For sheaves of
`R`-modules on a compact normal space `X`, the cover-colimit Čech cohomology `Hⁿ(X, F)` is
naturally isomorphic to the right derived functor `RⁿΓ(F)` of global sections. Both are computed
by the global sections of the Godement resolution
(`TauCeti.Topology.cechCohomologyIsoRightDerivedΓ_hom_app`). -/
def cechCohomologyIsoRightDerivedΓ (n : ℕ) :
    sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R) ⋙
        cechCohomology X (ModuleCat.{u} R) n ≅
      (Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerived n :=
  cechCohomologyIsoGodement n ≪≫ (rightDerivedΓIsoGodement n).symm

end TauCeti.Topology
