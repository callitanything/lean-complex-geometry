/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Sites/SheafCohomology/LongExactSequence.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda

/-!
# Consequences of the long exact cohomology sequence of abelian sheaves

Mathlib's `CategoryTheory.Sheaf.H.longSequence` is the long exact cohomology sequence

`⋯ ⟶ Hⁿ⁰(F₁) ⟶ Hⁿ⁰(F₂) ⟶ Hⁿ⁰(F₃) ⟶ Hⁿ¹(F₁) ⟶ Hⁿ¹(F₂) ⟶ Hⁿ¹(F₃) ⟶ ⋯`

of a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of abelian sheaves on a site `(C, J)`, as a
`ComposableArrows` in `AddCommGrpCat`. This file repackages the exactness of the three
consecutive pairs as `Function.Exact` statements about the underlying additive maps, which is the
form in which the sequence is used, and records the injectivity and vanishing consequences that
follow from it.

## Main declarations

* `CategoryTheory.Sheaf.H.map_injective`, the injectivity of `H⁰(F₁) →+ H⁰(F₂)`, which is where
  the sequence starts;
* `CategoryTheory.Sheaf.H.map_bijective_of_isIso`, the bijectivity of `Hⁿ(f)` for an
  isomorphism `f` of abelian sheaves;
* `CategoryTheory.Sheaf.H.exact_map_map`, `H.exact_map_δ` and `H.exact_δ_map`, the exactness of
  the sequence at `Hⁿ(F₂)`, at `Hⁿ⁰(F₃)` and at `Hⁿ¹(F₁)`;
* `CategoryTheory.Sheaf.H.map_g_surjective`, `H.subsingleton_X₂`, `H.subsingleton_X₃` and
  `H.subsingleton_X₁`, the vanishing consequences that the sequence is normally used for;
* `CategoryTheory.Sheaf.H.δ_surjective` and `H.δ_bijective`, the connecting map is onto, or an
  isomorphism, when the middle sheaf has no cohomology in the relevant degrees;
* `CategoryTheory.Sheaf.H'.postcomp_g_surjective`, `H'.subsingleton_X₃` and
  `H'.g_hom_app_surjective`, the corresponding statements for the cohomology `Hⁿ(V, -)` over an
  object `V` of the site, read off from the long exact `Ext` sequence out of the free abelian sheaf
  on `V`; the last is the degree zero case of the first, and says that
  sections over `V` of `F₂` map onto those of `F₃` when `H¹(V, F₁) = 0`, so that the sequence
  `0 ⟶ F₁(V) ⟶ F₂(V) ⟶ F₃(V) ⟶ 0` of sections is then short exact
  (`H'.shortExact_map_sheafSections`, an instance of
  `CategoryTheory.Sheaf.shortExact_map_sheafSections_of_surjective`);
* `CategoryTheory.Sheaf.H'.subsingleton_X₁` and `H'.subsingleton_X₁_one`, the dimension-shifting
  steps `Hⁿ(V, F₃) = 0 ⇒ Hⁿ⁺¹(V, F₁) = 0` and `F₂(V) ↠ F₃(V) ⇒ H¹(V, F₁) = 0` when `F₂` has no
  cohomology on `V` in the next degree, both instances of
  `H'.subsingleton_X₁_of_postcomp_g_surjective`.

The underlying exactness statements are Mathlib's `CategoryTheory.Sheaf.H.longSequence_exact₁'`,
`longSequence_exact₂'` and `longSequence_exact₃'`. Sheaf cohomology on the small Zariski site of a
scheme is the cohomology of a sheaf of modules; the module-level form of the sequence is in
`TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence`.
-/

public section

open CategoryTheory Abelian

universe w' w v u

namespace CategoryTheory

namespace Sheaf

namespace H

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
  {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : S.ShortExact)

/-- Cohomology takes the identity sheaf map to the identity morphism of abelian groups. -/
@[simp]
lemma ofHom_map_id (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    AddCommGrpCat.ofHom (map (𝟙 F) n) = 𝟙 (AddCommGrpCat.of (H F n)) := by
  ext x
  exact map_id_apply x

include hS

/-- The long exact cohomology sequence is exact at `Hⁿ¹(F₁)`. -/
theorem exact_δ_map (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    Function.Exact (δ hS n₀ n₁ h) (map S.f n₁) := by
  have := longSequence_exact₁' hS n₀ n₁ h
  rwa [ShortComplex.ab_exact_iff_function_exact] at this

/-- If `Hⁿ¹(F₂)` vanishes, then the connecting map `Hⁿ⁰(F₃) →+ Hⁿ¹(F₁)` is surjective. -/
theorem δ_surjective (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (_ : Subsingleton (H S.X₂ n₁)) :
    Function.Surjective (δ hS n₀ n₁ h) := fun x ↦
  (exact_δ_map hS n₀ n₁ h x).1 (Subsingleton.elim _ _)

end H

section Sections

open Opposite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] {S : ShortComplex (Sheaf J AddCommGrpCat.{v})}

end Sections

namespace H'

open Opposite TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]
  {S : ShortComplex (Sheaf J AddCommGrpCat.{v})} (hS : S.ShortExact)

include hS

/-- If `Hⁿ⁺¹(V, F₁)` vanishes, then `Hⁿ(V, F₂) ⟶ Hⁿ(V, F₃)` is surjective. Here `Hⁿ(V, -)` is
`Ext` out of the free abelian sheaf on `V` (`TauCeti.CategoryTheory.sheafH'_eq`), and the map is
postcomposition with `F₂ ⟶ F₃`. -/
theorem postcomp_g_surjective (V : C) (n : ℕ) (h : Subsingleton (S.X₁.H' (n + 1) V)) :
    Function.Surjective
      ((Ext.mk₀ S.g).postcomp ((freeYonedaSheafFunctor J).obj V) (add_zero n)) := by
  have : Subsingleton (Ext ((freeYonedaSheafFunctor J).obj V) S.X₁ (n + 1)) := by
    simpa only [sheafH'_eq] using h
  exact fun x₃ ↦ Ext.covariant_sequence_exact₃ _ hS x₃ rfl (Subsingleton.elim _ _)

/-- If `H¹(V, F₁)` vanishes, then every section of `F₃` over `V` lifts to a section of `F₂`. -/
theorem g_hom_app_surjective (V : C) (h : Subsingleton (S.X₁.H' 1 V)) :
    Function.Surjective (S.g.hom.app (op V)) := by
  intro s
  obtain ⟨x, hx⟩ := postcomp_g_surjective hS V 0 h
    (Ext.mk₀ ((freeYonedaSheafSectionsEquiv J V S.X₃).symm s))
  refine ⟨freeYonedaSheafSectionsEquiv J V S.X₂ (Ext.addEquiv₀ x), ?_⟩
  rw [← freeYonedaSheafSectionsEquiv_naturality_right]
  have hx' : Ext.addEquiv₀ x ≫ S.g = (freeYonedaSheafSectionsEquiv J V S.X₃).symm s :=
    (TauCeti.ext_addEquiv₀_comp_mk₀ x S.g).symm.trans <| (congrArg Ext.addEquiv₀ hx).trans <|
      Ext.addEquiv₀.apply_symm_apply _
  rw [hx', AddEquiv.apply_symm_apply]

/-- If `Hⁿ(V, F₂) ⟶ Hⁿ(V, F₃)` is surjective and `Hⁿ⁺¹(V, F₂)` vanishes, then so does
`Hⁿ⁺¹(V, F₁)`. -/
theorem subsingleton_X₁_of_postcomp_g_surjective (V : C) (n : ℕ)
    (hg : Function.Surjective
      ((Ext.mk₀ S.g).postcomp ((freeYonedaSheafFunctor J).obj V) (add_zero n)))
    (h₂ : Subsingleton (S.X₂.H' (n + 1) V)) : Subsingleton (S.X₁.H' (n + 1) V) := by
  rw [sheafH'_eq] at h₂ ⊢
  refine subsingleton_of_forall_eq 0 fun x₁ ↦ ?_
  obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x₁ (Subsingleton.elim _ _) rfl
  obtain ⟨x₂, rfl⟩ := hg x₃
  rw [AddMonoidHom.flip_apply, Ext.bilinearComp_apply_apply, Ext.comp_assoc_of_second_deg_zero,
    hS.comp_extClass, Ext.comp_zero]

/-- If `Hⁿ(V, F₃)` and `Hⁿ⁺¹(V, F₂)` vanish, then so does `Hⁿ⁺¹(V, F₁)`. -/
theorem subsingleton_X₁ (V : C) (n : ℕ) (h₃ : Subsingleton (S.X₃.H' n V))
    (h₂ : Subsingleton (S.X₂.H' (n + 1) V)) : Subsingleton (S.X₁.H' (n + 1) V) := by
  rw [sheafH'_eq] at h₃
  exact subsingleton_X₁_of_postcomp_g_surjective hS V n
    (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩) h₂

/-- If `H¹(V, F₂)` vanishes and every section of `F₃` over `V` lifts to a section of `F₂`, then
`H¹(V, F₁)` vanishes. This is the converse of `g_hom_app_surjective`. -/
theorem subsingleton_X₁_one (V : C) (hg : Function.Surjective (S.g.hom.app (op V)))
    (h₂ : Subsingleton (S.X₂.H' 1 V)) : Subsingleton (S.X₁.H' 1 V) := by
  refine subsingleton_X₁_of_postcomp_g_surjective hS V 0 (fun x₃ ↦ ?_) h₂
  obtain ⟨t, ht⟩ := hg (freeYonedaSheafSectionsEquiv J V S.X₃ (Ext.addEquiv₀ x₃))
  refine ⟨Ext.mk₀ ((freeYonedaSheafSectionsEquiv J V S.X₂).symm t), ?_⟩
  rw [AddMonoidHom.flip_apply, Ext.bilinearComp_apply_apply, Ext.mk₀_comp_mk₀,
    ← Ext.mk₀_addEquiv₀_apply x₃]
  congr 1
  rw [freeYonedaSheafSectionsEquiv_symm_naturality_right, ht, AddEquiv.symm_apply_apply]

end H'

end Sheaf

end CategoryTheory
