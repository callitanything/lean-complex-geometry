/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Sheaves/Flasque/Module.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Sites.GlobalSections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module
public import TauCeti.Topology.Sheaves.Flasque.Basic

/-!
# Flasque sheaves of modules are acyclic, also with supports

Let `R` be a commutative ring and `F` a flasque sheaf of `R`-modules on a topological space `X`,
that is, a sheaf all of whose restriction maps are surjective. This file proves that `F` has no
cohomology in positive degrees, in the three forms used for sheaves of `R`-modules in this
library:

* over an open `U`, `Extⁿ⁺¹(R_U, F) = 0`, where `R_U` is the free sheaf of `R`-modules on `U`;
* relative to an inclusion of opens `U ≤ V`, `Extⁿ⁺¹(R_{V,U}, F) = 0`, where `R_{V,U}` is the
  cokernel of `R_U ⟶ R_V`;
* with supports in a closed subset `S`, `H_Sⁿ⁺¹(W, F) = 0` for every open `W`.

This is the acyclicity input for computing the cohomology with supports `H_S^*(W, F)` of a sheaf
of `R`-modules (`CategoryTheory.Sheaf.supportedModuleH`) by flasque resolutions, the counterpart
of `CategoryTheory.Sheaf.relativeH'.subsingleton_succ_of_isFlasque` for sheaves of abelian
groups.

The proof is the classical dimension shift. Injective sheaves of `R`-modules are flasque, because
`Hom(-, I)` turns the monomorphism `R_U ⟶ R_V` of free sheaves into the restriction map of `I`.
Embedding a flasque `F` into an injective `I` gives a short exact sequence `0 ⟶ F ⟶ I ⟶ Q ⟶ 0`
whose sections over every open are short exact and whose cokernel `Q` is again flasque. Both
facts are Mathlib's theorems for flasque sheaves of abelian groups,
`TopCat.Sheaf.IsFlasque.epi_of_shortExact` and
`TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂`, applied to the underlying abelian sheaves.
The relative statement then follows from the long exact `Ext` sequence of
`0 ⟶ R_U ⟶ R_V ⟶ R_{V,U} ⟶ 0`: in degree one because sections of `F` over `U` extend to `V`,
and in higher degrees because `Extⁿ⁺¹(R_U, F)` and `Extⁿ⁺²(R_V, F)` vanish.

## Main declarations

* `CategoryTheory.Sheaf.isFlasque_of_injective_moduleCat`: injective sheaves of `R`-modules are
  flasque;
* `CategoryTheory.ShortComplex.ShortExact.surjective_app_of_isFlasque` and
  `CategoryTheory.ShortComplex.ShortExact.isFlasque_X₃_of_isFlasque`: in a short exact sequence
  `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of sheaves of `R`-modules with `F₁` flasque, sections of `F₃` lift to
  `F₂`, and `F₃` is flasque when `F₂` is;
* `CategoryTheory.ShortComplex.ShortExact.map_Γ_of_isFlasque`: global sections `Γ` keep such a
  short exact sequence short exact;
* `CategoryTheory.ShortComplex.Exact.surjective_cokernel_π_app_of_isFlasque` and
  `CategoryTheory.ShortComplex.Exact.exact_cokernel_π_app_of_isFlasque`: if `0 ⟶ A ⟶ B ⟶ C` is
  exact with `A` flasque, the sections over `U` of the cokernel of `B ⟶ C` are the cokernel of
  `B(U) ⟶ C(U)`, the surjectivity also using that `B` is flasque;
* `CategoryTheory.Sheaf.subsingleton_ext_freeModuleYonedaSheaf_succ_of_isFlasque`:
  `Extⁿ⁺¹(R_U, F) = 0` for flasque `F`;
* `CategoryTheory.Sheaf.subsingleton_ext_relativeFreeModuleYonedaSheaf_succ_of_isFlasque`:
  `Extⁿ⁺¹(R_{V,U}, F) = 0` for flasque `F`;
* `CategoryTheory.Sheaf.subsingleton_supportedModuleH_succ_of_isFlasque`: `H_Sⁿ⁺¹(W, F) = 0`
  for flasque `F`.

## References

* R. Hartshorne, *Algebraic Geometry*, III.2.4–2.5.
* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
* The Stacks Project, tag 09SY, Lemma 20.12.3, *Flasque sheaves*.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Abelian
open TauCeti.CategoryTheory

universe u

namespace CategoryTheory.ShortComplex.ShortExact

variable {X : TopCat.{u}} {R : Type u} [Ring R]
  {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))} (hS : S.ShortExact)
include hS

/-- If `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` is a short exact sequence of sheaves of `R`-modules with `F₁`
flasque, then every section of `F₃` lifts to a section of `F₂`. -/
theorem surjective_app_of_isFlasque [TopCat.Presheaf.IsFlasque S.X₁.obj] (U : (Opens X)ᵒᵖ) :
    Function.Surjective (S.g.hom.app U) :=
  have : TopCat.Presheaf.IsFlasque
      (S.map (sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}))).X₁.obj :=
    TopCat.Presheaf.isFlasque_comp S.X₁.obj _
  (AddCommGrpCat.epi_iff_surjective _).1 <| TopCat.Sheaf.IsFlasque.epi_of_shortExact
    (Sheaf.shortExact_map_sheafCompose_forget₂_moduleCat hS) (U := U.unop)

/-- If `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` is a short exact sequence of sheaves of `R`-modules with `F₁` and
`F₂` flasque, then `F₃` is flasque. -/
theorem isFlasque_X₃_of_isFlasque [TopCat.Presheaf.IsFlasque S.X₁.obj]
    [TopCat.Presheaf.IsFlasque S.X₂.obj] : TopCat.Presheaf.IsFlasque S.X₃.obj :=
  have : TopCat.Presheaf.IsFlasque
      (S.map (sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}))).X₁.obj :=
    TopCat.Presheaf.isFlasque_comp S.X₁.obj _
  have : TopCat.Presheaf.IsFlasque
      (S.map (sheafCompose _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}))).X₂.obj :=
    TopCat.Presheaf.isFlasque_comp S.X₂.obj _
  (TopCat.Presheaf.isFlasque_comp_iff S.X₃.obj _).1
    (TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂
      (Sheaf.shortExact_map_sheafCompose_forget₂_moduleCat hS))

/-- **Global sections are exact on flasque kernels.** If `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` is a short exact
sequence of sheaves of `R`-modules with `F₁` flasque, then
`0 ⟶ Γ(F₁) ⟶ Γ(F₂) ⟶ Γ(F₃) ⟶ 0` is short exact. -/
theorem map_Γ_of_isFlasque
    [TopCat.Presheaf.IsFlasque S.X₁.obj] :
    (S.map (Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R))).ShortExact := by
  obtain ⟨h, hm⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R))).1 inferInstance S hS
  refine ShortComplex.ShortExact.mk' h hm ?_
  -- `Γ` is the functor of sections over `X`, on which `F₂ ⟶ F₃` is surjective
  let e := Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} R) isTerminalTop
  have : Epi (((sheafSections _ _).obj (Opposite.op ⊤)).map S.g) :=
    (ModuleCat.epi_iff_surjective _).2 (hS.surjective_app_of_isFlasque (Opposite.op ⊤))
  have hg : (Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).map S.g =
      e.hom.app _ ≫ ((sheafSections _ _).obj (Opposite.op ⊤)).map S.g ≫ e.inv.app _ := by
    rw [← Category.assoc, ← e.hom.naturality, Category.assoc, Iso.hom_inv_id_app,
      Category.comp_id]
  dsimp
  rw [hg]
  infer_instance

end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.ShortComplex.Exact

variable {X : TopCat.{u}} {R : Type u} [Ring R]
  {E : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))} (hE : E.Exact)
include hE

end CategoryTheory.ShortComplex.Exact

namespace CategoryTheory.Sheaf

variable {X : TopCat.{u}} {R : Type u} [CommRing R]

/-- An injective sheaf of `R`-modules is flasque. -/
instance isFlasque_of_injective_moduleCat
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) [Injective F] :
    TopCat.Presheaf.IsFlasque F.obj where
  -- Given `s : I(V)` and `V ≤ U`, represent `s` by `R_V ⟶ I`, extend it along the monomorphism
  -- `R_V ⟶ R_U` using injectivity, and translate the extension back to a section.
  epi {U V} i := by
    rw [ModuleCat.epi_iff_surjective]
    intro s
    refine ⟨freeModuleYonedaSheafSectionsEquiv _ R U.unop F
      (Injective.factorThru ((freeModuleYonedaSheafSectionsEquiv _ R V.unop F).symm s)
        ((freeModuleYonedaSheafFunctor _ R).map i.unop)), ?_⟩
    have h := freeModuleYonedaSheafSectionsEquiv_naturality_left _ R i.unop F
      (Injective.factorThru ((freeModuleYonedaSheafSectionsEquiv _ R V.unop F).symm s)
        ((freeModuleYonedaSheafFunctor _ R).map i.unop))
    rw [Injective.comp_factorThru, LinearEquiv.apply_symm_apply] at h
    exact h.symm

end CategoryTheory.Sheaf
