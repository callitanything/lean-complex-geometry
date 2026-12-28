/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Sheaves/Cech/Pullback.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.CategoryTheory.Limits.Lattice

/-!
# Pullback maps of fixed-family Čech complexes

For a continuous map `f : X ⟶ Y` and a morphism of presheaves `α : P ⟶ f_* Q`,
`TopCat.Hom.cechComplexPullback` sends the Čech complex of `P` for a family `U` to the Čech
complex of `Q` for the inverse-image family. It uses the native tuple complex,
including repeated indices and empty intersections. No covering condition is needed. On each
tuple it applies the coefficient map (`TopCat.Hom.cechComplexPullback_f_π`), also when followed by
a refinement of the inverse-image family
(`TopCat.Hom.cechComplexPullback_comp_cechComplexMap_f_π`).

The map commutes with actual refinement functions, with the homotopies between the maps
induced by two refinement functions, and with coefficient morphisms, and it is an isomorphism when
the coefficient morphism is (`TopCat.Hom.isIso_cechComplexPullback`). Its inverse on homology then
also commutes with refinement maps (`TopCat.Hom.inv_homologyMap_cechComplexPullback_comp`).
Consequently, restriction to an open subspace can be performed before or after a
refinement. `TopologicalSpace.Opens.cechComplexRestrict` is this restriction map, with the
presheaf on the subspace obtained by evaluating on its open subsets regarded as opens of the
ambient space. These chain maps supply restriction maps before taking cover colimits.

On homology, refining an inverse-image family after pulling back agrees with refining first, then
pulling back and refining by any other map from the same family
(`TopCat.Hom.homologyMap_cechComplexPullback_comp_cechComplexMap`).

The construction uses `TauCeti.CategoryTheory.cechComplexCompIso`, and the refinement
maps are those of the Stacks Project, Cohomology of Sheaves, §20.15 (tag 09UY).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite
open TauCeti.CategoryTheory

universe u v w

variable {A : Type v} [Category.{w} A] [Preadditive A] [HasProducts.{u} A]
  {X Y : TopCat.{u}} (f : X ⟶ Y) {ι : Type u} (U : ι → Opens Y)
  {P : Y.Presheaf A} {Q : X.Presheaf A}

namespace TopCat.Hom

/-- The map of tuple Čech complexes induced by a continuous map and a morphism
`P ⟶ f_* Q`. The inverse-image family has the same index type as the original family. -/
def cechComplexPullback (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) :
    (cechComplexFunctor U).obj P ⟶
      (cechComplexFunctor (fun i ↦ (Opens.map f).obj (U i))).obj Q :=
  (cechComplexFunctor U).map α ≫
    (cechComplexCompIso (Opens.map f) U Q (fun _ _ ↦ inferInstance)).inv

/-- The pullback map is characterized by the coefficient map and the canonical comparison
between inverse images of intersections and intersections of inverse images. -/
@[reassoc (attr := simp)]
private theorem cechComplexPullback_comp_comparison
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) :
    cechComplexPullback f U α ≫
        (cechComplexCompIso (Opens.map f) U Q (fun _ _ ↦ inferInstance)).hom =
      (cechComplexFunctor U).map α := by
  simp [cechComplexPullback]

/-- Pullback along an isomorphism of coefficients is an isomorphism of Čech complexes. -/
instance isIso_cechComplexPullback (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) [IsIso α] :
    IsIso (cechComplexPullback f U α) := by
  rw [cechComplexPullback]
  infer_instance

/-- The refinement of inverse-image families induced by a refinement `φ` of families of opens of
`Y`: it has the same index map, with each inclusion pulled back along `f`. -/
def comapRefinement {ι₁ ι₂ : Type u} {U₁ : ι₁ → Opens Y} {U₂ : ι₂ → Opens Y}
    (φ : FormalCoproduct.mk _ U₁ ⟶ FormalCoproduct.mk _ U₂) :
    FormalCoproduct.mk _ (fun i ↦ (Opens.map f).obj (U₁ i)) ⟶
      FormalCoproduct.mk _ (fun i ↦ (Opens.map f).obj (U₂ i)) :=
  ⟨φ.f, fun i ↦ (Opens.map f).map (φ.φ i)⟩

/-- Pullback commutes with every actual refinement, not just with its induced cohomology map. -/
@[reassoc]
theorem cechComplexMap_comp_cechComplexPullback {κ : Type u} {V : κ → Opens Y}
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) :
    cechComplexMap P φ ≫ cechComplexPullback f U α =
      cechComplexPullback f V α ≫ cechComplexMap Q (comapRefinement f φ) := by
  rw [← cancel_mono (cechComplexCompIso (Opens.map f) U Q (fun _ _ ↦ inferInstance)).hom]
  simp only [Category.assoc, cechComplexPullback_comp_comparison]
  have h := cechComplexMap_comp_cechComplexCompIso_hom (Opens.map f) U Q
    (fun _ _ ↦ inferInstance) φ (fun _ _ ↦ inferInstance)
  exact (cechComplexMap_naturality P α φ).symm.trans <|
    ((cechComplexPullback_comp_comparison f V α =≫ _).symm.trans <|
      (Category.assoc _ _ _).trans (cechComplexPullback f V α ≫= h.symm))

end TopCat.Hom

namespace TopologicalSpace.Opens

open TopCat.Hom

end TopologicalSpace.Opens

namespace TopCat.Hom

variable [HasZeroObject A]

end TopCat.Hom
