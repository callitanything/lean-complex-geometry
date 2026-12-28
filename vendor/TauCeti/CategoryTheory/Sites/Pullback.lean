/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Sites/Pullback.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import TauCeti.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# Functoriality, exactness, and existence of sheaf pullback

This file develops basic properties of Mathlib's `CategoryTheory.Functor.sheafPullback`:

* **Sheafified left Kan extensions**: `sheafifiedLeftKanExtensionHomEquiv` combines the two
  universal properties and is natural in the receiving sheaf.
* **Colimits and additivity**: `isLeftAdjoint_sheafPullback` and `sheafPullback_additive`.
* **Functoriality**: mate transport yields `sheafPullbackId`, `sheafPullbackComp`,
  `sheafPullbackIso`, `sheafPullbackId'`, `sheafPullbackComp'`, and the coherence laws
  `sheafPullback_id_comp`, `sheafPullback_comp_id`, and `sheafPullback_assoc`, with
  `sheafPullbackComp'_assoc`, `sheafPullbackComp'_eq_isoWhiskerLeft_sheafPullbackId'` and
  `sheafPullbackComp'_eq_isoWhiskerRight_sheafPullbackId'` for arbitrary composites;
  `sheafPullbackId'_hom_app_constantSheaf` identifies `sheafPullbackId'` on a constant sheaf with
  the constant-sheaf comparison `sheafPullbackConstantSheafHom`, and
  `sheafPullbackComp'_hom_app_constantSheaf` shows that these comparisons are compatible with
  `sheafPullbackComp'`;
  `sheafAdjunctionContinuous_comp_unit_app` writes the unit of the adjunction for a composite
  through `sheafPullbackComp`.
* **Representables**: for a continuous functor `u : C ⥤ D` between subcanonical sites whose
  sheaf pushforward `u.sheafPushforwardContinuous (Type v) J K` admits a left adjoint
  (so `u.sheafPullback (Type v) J K` exists), `yonedaCompSheafPullbackIso` identifies
  `J.yoneda ⋙ u.sheafPullback (Type v) J K` with `u ⋙ K.yoneda`.
* **Adjoint continuous functors**: an adjunction `adj : F ⊣ G` between continuous functors yields
  `CategoryTheory.Adjunction.sheafPullbackIso : G.sheafPullback A K J ≅
  F.sheafPushforwardContinuous A J K`, which on representable sheaves of sets reduces to
  `adj.compYonedaIso.symm` (`sheafPullbackIso_symm_trans_yonedaCompSheafPullbackIso_eq`) and
  pointwise to `adj.homEquiv`.
* **Existence via essentially small subsites**: `u.sheafPushforwardContinuous A J K` is a right
  adjoint when `C` is `w`-essentially small, `D` is `w`-locally small, `A` has `w`-small colimits,
  and `(D, K)` has weak sheafification, and existence descends along continuous functors whose
  sheaf pushforward is an equivalence.
-/

public section

universe w v

namespace CategoryTheory

open Limits Opposite

namespace Functor

noncomputable section

section Exactness

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {D : Type*} [Category* D] {K : GrothendieckTopology D}
  (u : C ⥤ D) [u.IsContinuous J K]
  {A : Type*} [Category* A] [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]

/-- The pullback of sheaves along a continuous functor into a preadditive category is additive. -/
instance sheafPullback_additive [Preadditive A] : (u.sheafPullback A J K).Additive :=
  (u.sheafAdjunctionContinuous A J K).left_adjoint_additive

end Exactness

section SheafifiedLeftKanExtension

variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
variable (F : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [F.IsContinuous J K] [HasWeakSheafify K A]
variable (P : Sheaf J A) (G : Dᵒᵖ ⥤ A) (η : P.obj ⟶ F.op ⋙ G)
variable [G.IsLeftKanExtension η]

end SheafifiedLeftKanExtension

section Functoriality

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {E : Type*} [Category* E]

section Id

variable (A : Type*) [Category* A] (J : GrothendieckTopology C)

end Id

section Iso

variable {u u' : C ⥤ D} (e : u ≅ u') (A : Type*) [Category* A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [hu : u.IsContinuous J K] [u'.IsContinuous J K]
  [hRadj : (u.sheafPushforwardContinuous A J K).IsRightAdjoint]

variable [(u'.sheafPushforwardContinuous A J K).IsRightAdjoint]

end Iso

section Id'

variable {u₀ : C ⥤ C} (e : u₀ ≅ 𝟭 C) (A : Type*) [Category* A] (J : GrothendieckTopology C)
  [u₀.IsContinuous J J] [(u₀.sheafPushforwardContinuous A J J).IsRightAdjoint]

end Id'

section Comp

variable (u : C ⥤ D) (v : D ⥤ E) (A : Type*) [Category* A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (L : GrothendieckTopology E)
  [u.IsContinuous J K] [v.IsContinuous K L]
  [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]
  [(v.sheafPushforwardContinuous A K L).IsRightAdjoint]

end Comp

section Coherence

variable (u : C ⥤ D) (A : Type*) [Category* A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [u.IsContinuous J K] [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]

end Coherence

section Comp'

variable {u : C ⥤ D} {v : D ⥤ E} {uv : C ⥤ E} (e : u ⋙ v ≅ uv) (A : Type*) [Category* A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (L : GrothendieckTopology E)
  [u.IsContinuous J K] [v.IsContinuous K L] [uv.IsContinuous J L]
  [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]
  [(v.sheafPushforwardContinuous A K L).IsRightAdjoint]
  [(uv.sheafPushforwardContinuous A J L).IsRightAdjoint]

end Comp'

end Functoriality

section Existence

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  (u : C ⥤ D) (A : Type*) [Category* A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) [u.IsContinuous J K]

end Existence

section Yoneda

variable {C : Type*} [Category.{v} C] {D : Type*} [Category.{v} D]
  (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [J.Subcanonical] [K.Subcanonical] [u.IsContinuous J K]
  [(u.sheafPushforwardContinuous (Type v) J K).IsRightAdjoint]

end Yoneda

end

end Functor

namespace Adjunction

noncomputable section

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {F : C ⥤ D} {G : D ⥤ C}
  (adj : F ⊣ G) (A : Type*) [Category* A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [hF : F.IsContinuous J K] [G.IsContinuous K J]

variable [(G.sheafPushforwardContinuous A K J).IsRightAdjoint]

section Yoneda

variable {C' : Type*} [Category.{v} C'] {D' : Type*} [Category.{v} D']
  {F' : C' ⥤ D'} {G' : D' ⥤ C'} (adj' : F' ⊣ G')
  (J' : GrothendieckTopology C') (K' : GrothendieckTopology D')
  [J'.Subcanonical] [K'.Subcanonical]
  [hF' : F'.IsContinuous J' K'] [hG' : G'.IsContinuous K' J']
  [(G'.sheafPushforwardContinuous (Type v) K' J').IsRightAdjoint]

end Yoneda

end

end Adjunction

end CategoryTheory
