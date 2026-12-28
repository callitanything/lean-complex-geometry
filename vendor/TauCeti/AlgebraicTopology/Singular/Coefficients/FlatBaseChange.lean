/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/Coefficients/FlatBaseChange.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.RingTheory.Flat.Localization
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coefficients
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Contractible
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.Algebra.Group.Submonoid.Units
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Flat base change in singular homology

Let `S` be a flat `R`-algebra. Extension of scalars `M ↦ S ⊗[R] M` is then an exact functor
from `R`-modules to `S`-modules which preserves coproducts, so it commutes with singular homology:

`S ⊗[R] Hₙ(X; R) ≅ Hₙ(X; S)`

(`TauCeti.singularHomologyTensorIso`). This is the universal coefficient theorem for flat
coefficients, where the `Tor` term vanishes. It is the simplicial comparison
`SSet.homologyExtendScalarsIso` applied to the singular simplicial set. The exactness of
`S ⊗[R] -` is the instance `ModuleCat.preservesFiniteLimits_extendScalars_algebraMap`.

The main example is a localization `S = M⁻¹R` of `R` at a submonoid `M`, for instance
`ℚ = (ℤ ∖ 0)⁻¹ℤ` or `ℤ[1/d]`. Since `M⁻¹R ⊗[R] N` vanishes exactly when every element of `N` is
killed by an element of `M`, the homology with coefficients in `M⁻¹R` vanishes in a degree exactly
when the homology with coefficients in `R` is `M`-torsion there
(`TauCeti.isTorsion'_singularChains_homology_iff`). For `R = ℤ` and `S = ℚ`: the rational homology
of a space vanishes in a degree exactly when its integral homology is a torsion group there
(`TauCeti.isAddTorsion_singularChains_homology_iff`).

## Main declarations

* `TauCeti.singularHomologyTensorIso`: `S ⊗[R] Hₙ(X; R) ≅ Hₙ(X; S)` for a flat `R`-algebra `S`,
  natural in `X` (`TauCeti.singularHomologyTensorIso_hom_naturality`), with components given by
  `TauCeti.singularHomologyTensorIso_hom`.
* `TauCeti.isTorsion'_singularChains_homology_iff`: `Hₙ(X; R)` is `M`-torsion exactly when
  `Hₙ(X; M⁻¹R)` vanishes; `TauCeti.isTorsion'_singularChains_int_homology_iff` is the case
  `R = ℤ`.
* A path-connected space whose reduced integral homology is `S`-torsion up to degree `N` has the
  `S⁻¹ℤ`-homology of a point up to degree `N`:
  `isIso_singularHomologyMap_isTerminalPUnit_from_of_forall_isTorsion'_reducedSingularHomology`.
* `TauCeti.isAddTorsion_singularChains_homology_iff`: `Hₙ(X; ℤ)` is a torsion group exactly when
  `Hₙ(X; ℚ)` vanishes.
* `TauCeti.bijective_singularHomologyMap_baseChange_iff_isIso`,
  `TauCeti.isIso_singularHomologyMap_localization_iff`: characterization of when a continuous map
  induces an isomorphism on homology with localized coefficients.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.A.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TensorProduct

universe u

namespace TauCeti

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- **Flat base change in singular homology.** For a flat `R`-algebra `S`, singular homology with
coefficients in `S` is the extension of scalars of singular homology with coefficients in `R`:
`S ⊗[R] Hₙ(X; R) ≅ Hₙ(X; S)`, as `S`-modules. It is the simplicial comparison
`SSet.homologyExtendScalarsIso` for the singular simplicial set of `X`. -/
def singularHomologyTensorIso [Module.Flat R S] (X : TopCat.{u}) (n : ℕ) :
    ModuleCat.of S (S ⊗[R] ((singularChains R).obj X).homology n) ≅
      ((singularChains S).obj X).homology n :=
  (ModuleCat.extendScalarsAlgebraMapIso _).symm ≪≫
    -- The simplicial comparison takes its `R`-coefficients in `ULift R`.
    (ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).mapIso
      (HomologicalComplex.homologyMapIso (((SSet.chainComplexFunctor (ModuleCat.{u} R)).flip.obj
        (TopCat.toSSet.obj X)).mapIso ULift.moduleEquiv.toModuleIso) n).symm ≪≫
    (TopCat.toSSet.obj X).homologyExtendScalarsIso (algebraMap R S) n

/-- The identification `S ⊗[R] Hₙ(X; R) ≅ Hₙ(X; S)` identifies `S ⊗[R] Hₙ(X; R)` with the
extension of scalars of `Hₙ(X; R)`, changes the coefficients `R` into `ULift R`, and then applies
the simplicial comparison `SSet.homologyExtendScalarsIso`. -/
theorem singularHomologyTensorIso_hom [Module.Flat R S] (X : TopCat.{u}) (n : ℕ) :
    (singularHomologyTensorIso R S X n).hom =
      (ModuleCat.extendScalarsAlgebraMapIso _).inv ≫
        (ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).map
          (HomologicalComplex.homologyMap (((SSet.chainComplexFunctor (ModuleCat.{u} R)).flip.obj
            (TopCat.toSSet.obj X)).map ULift.moduleEquiv.toModuleIso.inv) n) ≫
        ((TopCat.toSSet.obj X).homologyExtendScalarsIso (algebraMap R S) n).hom :=
  (rfl)

/-- The identification `S ⊗[R] Hₙ(X; R) ≅ Hₙ(X; S)` is natural in the space `X`. -/
@[reassoc]
theorem singularHomologyTensorIso_hom_naturality [Module.Flat R S] {X Y : TopCat.{u}} (f : X ⟶ Y)
    (n : ℕ) :
    ModuleCat.ofHom ((HomologicalComplex.homologyMap ((singularChains R).map f) n).hom.baseChange
        S) ≫ (singularHomologyTensorIso R S Y n).hom =
      (singularHomologyTensorIso R S X n).hom ≫
        HomologicalComplex.homologyMap ((singularChains S).map f) n := by
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R S)
  -- Changing the coefficients `R` into `ULift R` is natural in the space.
  let e : ModuleCat.of R (ULift.{u} R) ≅ ModuleCat.of R R := ULift.moduleEquiv.toModuleIso
  have h := congrArg (fun g ↦ F.map (HomologicalComplex.homologyMap g n))
    (((SSet.chainComplexFunctor (ModuleCat.{u} R)).map e.inv).naturality (TopCat.toSSet.map f))
  simp only [HomologicalComplex.homologyMap_comp, F.map_comp] at h
  rw [singularHomologyTensorIso_hom, singularHomologyTensorIso_hom]
  -- The three squares name the same objects in different unfolded forms, so `rw` cannot match
  -- them in the goal, and they are chained explicitly.
  exact (ModuleCat.extendScalarsAlgebraMapIso_inv_naturality_assoc _ _).trans <|
    congrArg (_ ≫ ·) <| ((reassoc_of% h) _).trans <|
      congrArg (_ ≫ ·) (SSet.homologyExtendScalarsIso_hom_naturality _ (algebraMap R S) n)

end TauCeti
