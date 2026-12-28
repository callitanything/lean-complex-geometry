/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/ShortComplex/ShortExact.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Subobject.Limits
import TauCeti.CategoryTheory.Exact.KernelCokernelPair

/-!
# Short exact kernel and cokernel sequences

This file records that the canonical kernel sequence of an epimorphism and the canonical cokernel
sequence of a monomorphism are short exact, and that a short complex of functors with values in
an abelian category is short exact as soon as it is short exact objectwise. Componentwise binary
direct sums also preserve short exactness. The two maps of a short exact sequence split
simultaneously.

## Main statements

* `CategoryTheory.ShortComplex.ShortExact.isSplitMono_f_iff_isSplitEpi_g`: the initial map splits
  if and only if the final map splits.
* `CategoryTheory.ShortComplex.Exact.isIso_cokernelDesc`: in an exact sequence with epimorphic
  final map, the final map induces an isomorphism from the cokernel of the initial map.
* `TauCeti.kernelSequence_shortExact`: the kernel sequence of an epimorphism is short exact.
* `TauCeti.cokernelSequence_shortExact`: the cokernel sequence of a monomorphism is short exact.
* `TauCeti.cokernelCompSequence`: the sequence `cokernel a ⟶ cokernel (a ≫ b) ⟶ cokernel b` of
  composable `a` and `b`, with `TauCeti.cokernelCompSequence_shortExact` its short exactness when
  `b` is a monomorphism.
* `TauCeti.kernelCokernelCompSequence_snakeInput_L₀_shortExact`: for composable `a` and `b` with
  `a` an epimorphism, `kernel a ⟶ kernel (a ≫ b) ⟶ kernel b` is short exact.
* `TauCeti.kernelCokernelCompSequence_shortExact_of_mono_of_epi`: for composable `a` and `b` with
  `a` a monomorphism and `a ≫ b` an epimorphism, `kernel (a ≫ b) ⟶ kernel b ⟶ cokernel a` is
  short exact.
* `TauCeti.cokernelOfLEKernelSubobjectIso`: for an epimorphism `a`, the quotient of the kernel of
  `a ≫ b` by the kernel of `a` is the kernel of `b`.
* `TauCeti.cokernelKernelSubobjectArrowIso`: for an epimorphism `a`, the quotient by the kernel of
  `a` is the target of `a`.
* `TauCeti.cokernelSequenceToCokernelCompSequence`: the morphism from `Y ⟶ Z ⟶ cokernel b` to
  that sequence.
* `TauCeti.cokernelCompSequenceMap`: the morphism between two such sequences induced by a
  commutative ladder between the composable pairs.
* `CategoryTheory.ShortComplex.shortExact_iff_forall_evaluation`: a short complex of functors is
  short exact if and only if it is short exact after evaluation at every object, with
  `CategoryTheory.ShortComplex.shortExact_of_forall_evaluation` the backward direction.
* `CategoryTheory.ShortComplex.Exact.shortExact_factorThruImage`: an exact sequence
  `0 ⟶ X₁ ⟶ X₂ ⟶ X₃` gives the short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ image (X₂ ⟶ X₃) ⟶ 0`.
* `CategoryTheory.ShortComplex.shortExact_image_ι_cokernel_π`: the sequence
  `0 ⟶ image g ⟶ Y ⟶ cokernel g ⟶ 0` of a morphism `g : X ⟶ Y` is short exact.
* `CategoryTheory.ShortComplex.ShortExact.biprod`: a componentwise binary direct sum of short
  exact sequences is short exact.
* `CategoryTheory.ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono`: precomposing the first map
  of an exact sequence with an epimorphism and postcomposing the second with a monomorphism keeps
  it exact.
* `CategoryTheory.ShortComplex.ShortExact.of_isColimit_cokernelCofork`: the cokernel of a morphism
  of short exact sequences whose third component is a monomorphism is short exact; the source
  only needs to be exact with an epimorphic second map.
* `CategoryTheory.Functor.cokernelMapFToMapX₃`: for a functor `G` and a short complex
  `X ⟶ I ⟶ Q`, the morphism `coker (G X ⟶ G I) ⟶ G Q`, with
  `CategoryTheory.Functor.shortExact_cokernelMapFToMapX₃` the short exactness of
  `0 ⟶ coker (G X ⟶ G I) ⟶ G Q ⟶ coker (G I ⟶ G Q) ⟶ 0` when `G` is left exact and `X ⟶ I ⟶ Q`
  is short exact.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The second map in the kernel sequence of an epimorphism is an epimorphism. -/
instance epi_kernelSequence_g {X Y : C} (f : X ⟶ Y) [Epi f] :
    Epi (ShortComplex.kernelSequence f).g :=
  (inferInstance : Epi f)

/-- The kernel sequence of an epimorphism is short exact. -/
lemma kernelSequence_shortExact {X Y : C} (f : X ⟶ Y) [Epi f] :
    (ShortComplex.kernelSequence f).ShortExact :=
  { exact := ShortComplex.kernelSequence_exact _ }

/-- The first map in the cokernel sequence of a monomorphism is a monomorphism. -/
instance mono_cokernelSequence_f {X Y : C} (f : X ⟶ Y) [Mono f] :
    Mono (ShortComplex.cokernelSequence f).f :=
  (inferInstance : Mono f)

/-- The cokernel sequence of a monomorphism is short exact. -/
lemma cokernelSequence_shortExact {X Y : C} (f : X ⟶ Y) [Mono f] :
    (ShortComplex.cokernelSequence f).ShortExact :=
  { exact := ShortComplex.cokernelSequence_exact _ }

section Comp

variable {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z)

variable {a b} {X' Y' Z' : C} {a' : X' ⟶ Y'} {b' : Y' ⟶ Z'} (u₁ : X ⟶ X') (u₂ : Y ⟶ Y')
  (u₃ : Z ⟶ Z') (w₁ : u₁ ≫ a' = a ≫ u₂) (w₂ : u₂ ≫ b' = b ≫ u₃)

end Comp

end TauCeti

namespace CategoryTheory.ShortComplex

open Limits

/-- In a short exact sequence, the initial map is a split monomorphism exactly when the final
map is a split epimorphism. -/
theorem ShortExact.isSplitMono_f_iff_isSplitEpi_g {C : Type u} [Category.{v} C] [Preadditive C]
    [Balanced C] {S : ShortComplex C} (hS : S.ShortExact) :
    IsSplitMono S.f ↔ IsSplitEpi S.g := by
  constructor
  · intro hf
    exact (Splitting.ofExactOfRetraction S hS.exact
      (retraction S.f) (IsSplitMono.id S.f) hS.epi_g).isSplitEpi_g
  · intro hg
    exact (Splitting.ofExactOfSection S hS.exact
      (section_ S.g) (IsSplitEpi.id S.g) hS.mono_f).isSplitMono_f

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Exactness of a short complex of functors is checked objectwise. -/
lemma exact_of_forall_evaluation {J : Type*} [Category* J] (S : ShortComplex (J ⥤ C))
    (h : ∀ j, (S.map ((evaluation J C).obj j)).Exact) : S.Exact := by
  rw [exact_iff_isZero_homology]
  exact Functor.isZero _ fun j ↦ ((exact_iff_isZero_homology _).1 (h j)).of_iso
    (S.mapHomologyIso ((evaluation J C).obj j)).symm

/-- **Short exactness of functors is checked objectwise.** A short complex of functors with values
in an abelian category is short exact if it becomes short exact after evaluation at every object.
-/
lemma shortExact_of_forall_evaluation {J : Type*} [Category* J] (S : ShortComplex (J ⥤ C))
    (h : ∀ j, (S.map ((evaluation J C).obj j)).ShortExact) : S.ShortExact := by
  have (j : J) : Mono (S.f.app j) := (h j).mono_f
  have (j : J) : Epi (S.g.app j) := (h j).epi_g
  have : Mono S.f := NatTrans.mono_of_mono_app S.f
  have : Epi S.g := NatTrans.epi_of_epi_app S.g
  exact ShortExact.mk' (exact_of_forall_evaluation S fun j ↦ (h j).exact)
    inferInstance inferInstance

/-- If `X₁ ⟶ X₂ ⟶ X₃` is exact and `X₁ ⟶ X₂` is a monomorphism, then
`0 ⟶ X₁ ⟶ X₂ ⟶ image (X₂ ⟶ X₃) ⟶ 0` is short exact. -/
lemma Exact.shortExact_factorThruImage {S : ShortComplex C} (hS : S.Exact) [Mono S.f] :
    (ShortComplex.mk S.f (factorThruImage S.g) (comp_factorThruImage_eq_zero S.zero)).ShortExact
    where
  exact := exact_of_g_is_cokernel _ hS.isColimitImage

/-- For a morphism `g : X ⟶ Y`, the sequence `0 ⟶ image g ⟶ Y ⟶ cokernel g ⟶ 0` is short
exact. -/
lemma shortExact_image_ι_cokernel_π {X Y : C} (g : X ⟶ Y) :
    (ShortComplex.mk (image.ι g) (cokernel.π g)
      (image_ι_comp_eq_zero (cokernel.condition g))).ShortExact where
  exact := exact_of_f_is_kernel _ (exact_cokernel g).isLimitImage'

/-- **The cokernel of a morphism into a short exact sequence.** Let `v : L₁ ⟶ L₂` be a morphism
from an exact sequence `L₁` whose second map is an epimorphism to a short exact sequence `L₂`, and
suppose that the third component of `v` is a monomorphism. Then the cokernel `L₃` of `v`, computed
componentwise, is short exact. This is the snake lemma in the case where the kernel of the third
component, and hence the connecting morphism, vanishes. -/
lemma ShortExact.of_isColimit_cokernelCofork {L₁ L₂ L₃ : ShortComplex C} (h₂ : L₂.ShortExact)
    (h₁ : L₁.Exact) [Epi L₁.g] (v : L₁ ⟶ L₂) [Mono v.τ₃] (π : L₂ ⟶ L₃) (w : v ≫ π = 0)
    (hπ : IsColimit (CokernelCofork.ofπ π w)) : L₃.ShortExact := by
  have := h₂.epi_g
  let S : SnakeInput C :=
    { L₀ := kernel v
      L₁ := L₁
      L₂ := L₂
      L₃ := L₃
      v₀₁ := kernel.ι v
      v₁₂ := v
      v₂₃ := π
      h₀ := kernelIsKernel v
      h₃ := hπ
      L₁_exact := h₁
      epi_L₁_g := inferInstance
      L₂_exact := h₂.exact
      mono_L₂_f := h₂.mono_f }
  have hδ : S.δ = 0 := (KernelFork.IsLimit.isZero_of_mono S.h₀τ₃).eq_of_src _ _
  exact ShortExact.mk' S.L₃_exact (S.L₂'_exact.mono_g hδ) S.epi_L₃_g

end CategoryTheory.ShortComplex

namespace CategoryTheory.Functor

open Limits

section CokernelComparison

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (G : C ⥤ D)
  [G.Additive] [PreservesFiniteLimits G] {S : ShortComplex C} (hS : S.ShortExact)

end CokernelComparison

end CategoryTheory.Functor
