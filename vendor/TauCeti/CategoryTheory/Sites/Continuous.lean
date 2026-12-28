/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Sites/Continuous.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

/-!
# Exactness properties of the pushforward along a continuous functor

Let `u : C ⥤ D` be a continuous functor from a site `(C, J)` to a site `(D, K)`. The pushforward
`u.sheafPushforwardContinuous A J K`, sending a sheaf `F` on `D` to `F ∘ u` on `C`, is additive
when `A` is preadditive, and preserves limits of any shape `I` that `A` has (in particular finite
limits and sequential limits), since limits of sheaves are computed on the underlying presheaves.

When `u` is moreover cocontinuous (`u.IsCocontinuous J K`), precomposition with `u.op` preserves
locally surjective morphisms (`CategoryTheory.Presheaf.isLocallySurjective_whisker`), so
`u.sheafPushforwardContinuous` preserves local surjectivity, and hence preserves epimorphisms of
`Type w`-valued sheaves when `K` admits sheafification (`[HasSheafify K (Type w)]`), and of
`A`-valued sheaves under `[J.HasSheafCompose (forget A)]` and the standard hypotheses on `(D, K)`
and `A` identifying epimorphisms in `Sheaf K A` with locally surjective morphisms.

Pushforward along natural transformations of continuous functors is contravariant
(`CategoryTheory.Functor.sheafPushforwardContinuousNatTrans_comp`). For adjunctions of continuous
functors, the mate of a transformation of sheaf pushforwards can be computed by taking the mate on
the underlying sites and then precomposing
(`CategoryTheory.Adjunction.mateEquiv_sheafPushforwardContinuousNatTrans`); precomposition
reverses the order of the two adjunctions.
-/

public section

universe w

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {D : Type*} [Category* D] (u : C ⥤ D)
  (A : Type*) [Category* A] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [u.IsContinuous J K]

/-- The pushforward of sheaves along a continuous functor is additive. -/
instance [Preadditive A] : (u.sheafPushforwardContinuous A J K).Additive where
  map_add := rfl

/-- The pushforward of sheaves along a continuous functor preserves limits of any shape that `A`
has, since limits of sheaves are computed on the underlying presheaves. -/
instance preservesLimitsOfShape_sheafPushforwardContinuous {I : Type*} [Category* I]
    [HasLimitsOfShape I A] :
    PreservesLimitsOfShape I (u.sheafPushforwardContinuous A J K) := by
  have : PreservesLimitsOfShape I (u.sheafPushforwardContinuous A J K ⋙ sheafToPresheaf J A) :=
    preservesLimitsOfShape_of_natIso (u.sheafPushforwardContinuousCompSheafToPresheafIso A J K).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf J A)

/-- The pushforward of sheaves along a continuous functor preserves finite limits, since limits
of sheaves are computed on the underlying presheaves. -/
instance [HasFiniteLimits A] : PreservesFiniteLimits (u.sheafPushforwardContinuous A J K) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- If `u : C ⥤ D` is both continuous and cocontinuous, then `u.sheafPushforwardContinuous A J K`
preserves locally surjective morphisms of sheaves. -/
instance isLocallySurjective_sheafPushforwardContinuous_map
    {FA : A → A → Type*} {CA : A → Type*} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
    [ConcreteCategory A FA] [u.IsCocontinuous J K] {F G : Sheaf K A} (φ : F ⟶ G)
    [Sheaf.IsLocallySurjective φ] :
    Sheaf.IsLocallySurjective ((u.sheafPushforwardContinuous A J K).map φ) := by
  rw [← Sheaf.isLocallySurjective_sheafToPresheaf_map_iff,
    ← Presheaf.isLocallySurjective_comp_iff J _
      ((u.sheafPushforwardContinuousCompSheafToPresheafIso A J K).hom.app G),
    ← Functor.comp_map,
    (u.sheafPushforwardContinuousCompSheafToPresheafIso A J K).hom.naturality φ,
    Presheaf.comp_isLocallySurjective_iff, Functor.comp_map, whiskeringLeft_obj_map]
  have : Presheaf.IsLocallySurjective K ((sheafToPresheaf K A).map φ) :=
    (Sheaf.isLocallySurjective_sheafToPresheaf_map_iff φ).2 ‹_›
  exact Presheaf.isLocallySurjective_whisker J K u ((sheafToPresheaf K A).map φ)

end CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] {F F' F'' : C ⥤ D}
  (A : Type*) [Category* A] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [F.IsContinuous J K] [F'.IsContinuous J K] [F''.IsContinuous J K]

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    {G : C ⥤ E} {H : D ⥤ F}

end CategoryTheory.Adjunction
