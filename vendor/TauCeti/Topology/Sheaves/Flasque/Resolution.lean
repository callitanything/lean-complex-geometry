/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Sheaves/Flasque/Resolution.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.CategoryTheory.Abelian.AcyclicResolution
public import TauCeti.Topology.Sheaves.Flasque.Locality
public import TauCeti.Topology.Sheaves.Flasque.Module
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Flasque resolutions compute the derived functors of global sections

Let `R` be a commutative ring and `X` a topological space. Flasque sheaves of `R`-modules form a
class adapted to the global sections functor `Γ`, in the sense of
`TauCeti/CategoryTheory/Abelian/AcyclicResolution.lean`: injective sheaves are flasque, the
cokernel of a monomorphism between flasque sheaves is flasque, and `Γ` keeps a short exact sequence
`0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` with `F₁` flasque exact
(`CategoryTheory.ShortComplex.ShortExact.map_Γ_of_isFlasque`). Hence a
flasque resolution `0 ⟶ F ⟶ K⁰ ⟶ K¹ ⟶ ⋯` computes the right derived functors of `Γ`:
`RⁿΓ(F) ≅ Hⁿ(Γ(K))`. More generally, a bounded below complex `K` of flasque sheaves computes the
bounded below right derived functor of `Γ`: the natural map `Γ(K) ⟶ RΓ(K)` is an isomorphism in
the bounded below derived category of `R`-modules. No hypothesis is made on `X`.

The right derived functors of `Γ` are Mathlib's `CategoryTheory.Functor.rightDerived`, defined
through injective resolutions, and its bounded below right derived functor is Mathlib's
`CategoryTheory.Functor.rightDerivedFunctorPlus`. Additivity of `Γ`, which they require, and the
existence of the derived categories are kept as instance arguments.

## Main definitions and results

* `CategoryTheory.Sheaf.quasiIso_map_Γ_of_isFlasque`: for a flasque resolution `K` and a
  comparison map `φ : K ⟶ I` to an injective resolution, `Γ(φ)` is a quasi-isomorphism.
* `CategoryTheory.Sheaf.rightDerivedΓObjIsoOfIsFlasque`: `RⁿΓ(F) ≅ Hⁿ(Γ(K))` for a flasque
  resolution `K` of `F`, characterized through any injective resolution and comparison map by
  `CategoryTheory.Sheaf.rightDerivedΓObjIsoOfIsFlasque_hom_comp_homologyMap`, and in degree `0`
  by `CategoryTheory.Sheaf.toRightDerivedZero_app_comp_rightDerivedΓObjIsoOfIsFlasque_hom`.
* `CategoryTheory.Sheaf.rightDerivedΓIsoOfIsFlasque`: the natural isomorphism for a functorial
  flasque resolution.
* `CategoryTheory.Sheaf.isIso_rightDerivedFunctorPlusUnit_app_Γ_of_isFlasque`: for a bounded below
  complex `K` of flasque sheaves, `Γ(K) ⟶ RΓ(K)` is an isomorphism in `D⁺(R)`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition III.1.2A and
  Lemma III.2.4.
* The Stacks Project, Cohomology of Sheaves, Lemma 20.12.3 (tag 09SY), and Derived Categories,
  Lemma 13.15.6 (tag 05T8) and Lemma 13.16.7 (tag 015E).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace CochainComplex

universe u

namespace CategoryTheory.Sheaf

variable {X : TopCat.{u}} {R : Type u} [CommRing R]
  [(Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).Additive]

variable {F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)}
  {K : CochainComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) ℕ}
  (ι : (single₀ _).obj F ⟶ K) [QuasiIso ι] (hK : ∀ n, TopCat.Presheaf.IsFlasque (K.X n).obj)

omit [(Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).Additive] in
private lemma isFlasque_X₃
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))) (hS : S.ShortExact)
    (h₁ : isFlasque X _ S.X₁) (h₂ : isFlasque X _ S.X₂) : isFlasque X _ S.X₃ :=
  have : TopCat.Presheaf.IsFlasque S.X₁.obj := isFlasque_iff.mp h₁
  have : TopCat.Presheaf.IsFlasque S.X₂.obj := isFlasque_iff.mp h₂
  isFlasque_iff.mpr hS.isFlasque_X₃_of_isFlasque

private lemma shortExact_map_Γ_of_isFlasque
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))) (hS : S.ShortExact)
    (h₁ : isFlasque X _ S.X₁) (_ : isFlasque X _ S.X₂) :
    (S.map (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R))).ShortExact :=
  have : TopCat.Presheaf.IsFlasque S.X₁.obj := isFlasque_iff.mp h₁
  hS.map_Γ_of_isFlasque

/-- A functorial flasque resolution computes the native right derived functors of global
sections, naturally in the sheaf. No injectivity of the terms of the resolution is assumed. -/
noncomputable def rightDerivedΓIsoOfIsFlasque
    (K : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R) ⥤
      CochainComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) ℕ)
    (ι : single₀ _ ⟶ K) [∀ F, QuasiIso (ι.app F)]
    (hK : ∀ F n, TopCat.Presheaf.IsFlasque ((K.obj F).X n).obj) (n : ℕ) :
    (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerived n ≅
      K ⋙ (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _ ⋙
        HomologicalComplex.homologyFunctor _ _ n :=
  Functor.rightDerivedIsoOfResolution (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R))
    (isFlasque X _) (fun _ _ ↦ isFlasque_iff.mpr (isFlasque_of_injective_moduleCat _)) isFlasque_X₃
    shortExact_map_Γ_of_isFlasque K ι (fun F n ↦ isFlasque_iff.mpr (hK F n)) n

variable [HasDerivedCategory (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))]
  [HasDerivedCategory (ModuleCat.{u} R)]

end CategoryTheory.Sheaf
