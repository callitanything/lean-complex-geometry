/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/HomologySequenceLemmas.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Lemmas on the homology sequence of a short exact sequence of complexes

Let `φ : S₁ ⟶ S₂` be a morphism between two short exact sequences of homological complexes in an
abelian category. Mathlib's `HomologicalComplex.HomologySequence.quasiIso_τ₃` shows that `φ.τ₃`
is a quasi-isomorphism when `φ.τ₁` and `φ.τ₂` are. This file proves the corresponding statement
for the middle map: `φ.τ₂` is a quasi-isomorphism when `φ.τ₁` and `φ.τ₃` are. This lets one
transfer a quasi-isomorphism to the middle terms of short exact sequences after comparing their
outer terms, as for the short exact sequences associated with maps of mapping cones. It also proves
the degreewise statements for the left map `φ.τ₁`, which are the dimension-shifting steps that
compare the homology of a kernel with that of a cokernel one degree lower. For a single short
exact sequence, it characterizes when either of its maps is a quasi-isomorphism by acyclicity of
the opposite outer term, and, when every degree has a successor and a predecessor, the acyclicity
of its middle term by the invertibility of its connecting maps.

Let `S : A ⟶ X ⟶ Q` be a short exact sequence of complexes and `b : X ⟶ Y` a quasi-isomorphism
such that the composite `A ⟶ X ⟶ Y` is an epimorphism, with kernel `K` presented by a second short
exact sequence `T : K ⟶ A ⟶ Y`. Then the connecting map `Hᵢ(Q) ⟶ Hⱼ(A)` of `S` lifts along
`K ⟶ A` to an isomorphism `Hᵢ(Q) ≅ Hⱼ(K)`: it is the connecting map of the short exact sequence
`K ⟶ ker b ⟶ Q` (`TauCeti.kernelCokernelCompSequence_shortExact_of_mono_of_epi`), whose middle
term is acyclic because `b` is an epimorphic quasi-isomorphism. This computes the relative homology
of a pair whose subspace maps surjectively on chains onto a space weakly equivalent to the ambient
space, for instance when the subspace is a covering space of it with nonempty fibres: the relative
homology is then the shifted homology of the kernel of that surjection.

It computes the connecting map of a short exact sequence of complexes on all cycles of the third
term at once: pulling back the degreewise epimorphism onto the third term along its cycles gives an
epimorphism onto the cycles together with the lifts that the definition of the connecting map
needs.

It also proves that the connecting maps of a `3 × 3` diagram of complexes with short exact rows
and columns anticommute: the two composites of connecting maps from the homology of one corner to
that of the opposite corner differ by a sign. Both composites factor through the connecting maps of
two auxiliary short exact sequences, `ker (X₂₂ ⟶ X₃₃) ⟶ X₂₂ ⟶ X₃₃` and
`X₁₁ ⟶ X₁₂ ⊞ X₂₁ ⟶ ker (X₂₂ ⟶ X₃₃)`, and the sign is that of the first map `(f, -f)` of the
second one. This is the sign rule behind the compatibility of products with connecting maps in each
variable, such as for the cup product in Tate cohomology.

## Main results

* `HomologicalComplex.HomologySequence.mono_homologyMap_τ₂`,
  `HomologicalComplex.HomologySequence.epi_homologyMap_τ₂`,
  `HomologicalComplex.HomologySequence.isIso_homologyMap_τ₂`: sufficient conditions for `φ.τ₂`
  to induce a mono, epi or iso in a given degree.
* `HomologicalComplex.HomologySequence.quasiIso_τ₂`: if `φ.τ₁` and `φ.τ₃` are
  quasi-isomorphisms, so is `φ.τ₂`.
* `HomologicalComplex.HomologySequence.mono_homologyMap_τ₁`,
  `HomologicalComplex.HomologySequence.epi_homologyMap_τ₁`,
  `HomologicalComplex.HomologySequence.isIso_homologyMap_τ₁`: sufficient conditions for `φ.τ₁`
  to induce a mono, epi or iso in a given degree.
* `HomologicalComplex.HomologySequence.quasiIso_τ₁`: if `φ.τ₂` and `φ.τ₃` are
  quasi-isomorphisms, so is `φ.τ₁`.
* `CategoryTheory.ShortComplex.ShortExact.quasiIso_f_iff`,
  `CategoryTheory.ShortComplex.ShortExact.quasiIso_g_iff`: in a short exact sequence of
  complexes, the first map is a quasi-isomorphism if and only if the third term is acyclic, and
  the second map is one if and only if the first term is acyclic.
* `CategoryTheory.ShortComplex.ShortExact.quasiIsoAt_g`: the degreewise form, read off from the
  long exact homology sequence: the second map is a quasi-isomorphism in degree `i` as soon as the
  first term is exact in degree `i` and in the degree following `i`.
* `CategoryTheory.ShortComplex.ShortExact.acyclic_X₂_iff_forall_isIso_δ`: when every degree has a
  successor and a predecessor, the middle term is acyclic if and only if every connecting map is
  an isomorphism.
* `CategoryTheory.ShortComplex.ShortExact.exists_cycles_lift_δ`: the connecting map of a short
  exact sequence of complexes, computed on all cycles at once through a pullback lift.
* `CategoryTheory.ShortComplex.ShortExact.liftδIso`,
  `CategoryTheory.ShortComplex.ShortExact.liftδIso_hom_comp_homologyMap`: the connecting map of a
  short exact sequence `A ⟶ X ⟶ Q` lifts to an isomorphism `Hᵢ(Q) ≅ Hⱼ(K)` along the kernel
  `K ⟶ A` of an epimorphism `A ⟶ Y` factoring through a quasi-isomorphism `X ⟶ Y`.
* `HomologicalComplex.HomologySequence.δ_comp_δ_eq_neg`: the connecting maps of a `3 × 3` diagram
  with short exact rows and columns anticommute.
-/

public section

open CategoryTheory ComposableArrows Abelian

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
  {S₁ S₂ : ShortComplex (HomologicalComplex C c)} (φ : S₁ ⟶ S₂)
  (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)

namespace HomologicalComplex

namespace HomologySequence

include hS₁ hS₂

/-- The map `φ.τ₁` is injective on homology in degree `j` if `φ.τ₂` is injective in degree `j`,
and in the degrees preceding `j` the map `φ.τ₂` is surjective and `φ.τ₃` is injective. -/
lemma mono_homologyMap_τ₁ (j : ι)
    (h₁ : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₂ i))
    (h₂ : ∀ i, c.Rel i j → Mono (homologyMap φ.τ₃ i))
    (h₃ : Mono (homologyMap φ.τ₂ j)) :
    Mono (homologyMap φ.τ₁ j) := by
  by_cases hj : ∃ i, c.Rel i j
  · obtain ⟨i, hij⟩ := hj
    -- The exact sequence `H_i(X₂) ⟶ H_i(X₃) ⟶ H_j(X₁) ⟶ H_j(X₂)`.
    apply mono_of_epi_of_mono_of_mono
      ((δ₀Functor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS₁ hS₂ i j hij))
    · exact (composableArrows₅_exact hS₁ i j hij).δ₀.δlast
    · exact (composableArrows₅_exact hS₂ i j hij).δ₀.δlast
    · exact h₁ i hij
    · exact h₂ i hij
    · exact h₃
  · -- With no preceding degree, `H_j(X₁) ⟶ H_j(X₂)` is injective.
    have := hS₁.mono_f
    have := mono_homologyMap_of_mono_of_not_rel S₁.f j (by simpa using hj)
    have h := (homologyFunctor C c j).congr_map φ.comm₁₂
    simp only [homologyFunctor_map, homologyMap_comp] at h
    exact mono_of_mono_fac h

/-- The map `φ.τ₁` is surjective on homology in degree `j` if `φ.τ₂` is surjective and `φ.τ₃` is
injective in degree `j`, and `φ.τ₃` is surjective in the degrees preceding `j`. -/
lemma epi_homologyMap_τ₁ (j : ι)
    (h₁ : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₃ i))
    (h₂ : Epi (homologyMap φ.τ₂ j))
    (h₃ : Mono (homologyMap φ.τ₃ j)) :
    Epi (homologyMap φ.τ₁ j) := by
  by_cases hj : ∃ i, c.Rel i j
  · obtain ⟨i, hij⟩ := hj
    -- The exact sequence `H_i(X₃) ⟶ H_j(X₁) ⟶ H_j(X₂) ⟶ H_j(X₃)`.
    apply epi_of_epi_of_epi_of_mono
      ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS₁ hS₂ i j hij))
    · exact (composableArrows₅_exact hS₁ i j hij).δ₀.δ₀
    · exact (composableArrows₅_exact hS₂ i j hij).δ₀.δ₀
    · exact h₁ i hij
    · exact h₂
    · exact h₃
  · have := hS₂.mono_f
    have := mono_homologyMap_of_mono_of_not_rel S₂.f j (by simpa using hj)
    exact epi_of_mono_of_epi_of_mono (mapComposableArrows₂ φ j)
      (composableArrows₂_exact hS₁ j) (composableArrows₂_exact hS₂ j) this h₂ h₃

/-- The map `φ.τ₁` is an isomorphism on homology in degree `j` if `φ.τ₂` is an isomorphism and
`φ.τ₃` is injective in degree `j`, and in the degrees preceding `j` the map `φ.τ₂` is surjective
and `φ.τ₃` is an isomorphism. -/
lemma isIso_homologyMap_τ₁ (j : ι)
    (h₁ : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₂ i))
    (h₂ : ∀ i, c.Rel i j → IsIso (homologyMap φ.τ₃ i))
    (h₃ : IsIso (homologyMap φ.τ₂ j))
    (h₄ : Mono (homologyMap φ.τ₃ j)) :
    IsIso (homologyMap φ.τ₁ j) := by
  have := mono_homologyMap_τ₁ φ hS₁ hS₂ j h₁ (fun i hij ↦ have := h₂ i hij; inferInstance)
    inferInstance
  have := epi_homologyMap_τ₁ φ hS₁ hS₂ j (fun i hij ↦ have := h₂ i hij; inferInstance)
    inferInstance h₄
  exact isIso_of_mono_of_epi _

/-- **Two out of three for the left map.** In a morphism of short exact sequences of complexes, if
`φ.τ₂` and `φ.τ₃` are quasi-isomorphisms, so is the left map `φ.τ₁`. -/
lemma quasiIso_τ₁ (h₂ : QuasiIso φ.τ₂) (h₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₁ := by
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply isIso_homologyMap_τ₁ φ hS₁ hS₂
  all_goals infer_instance

end HomologySequence

end HomologicalComplex

/-! ### Short exact sequences with an acyclic outer term -/

namespace CategoryTheory.ShortComplex.ShortExact

open HomologicalComplex

variable {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)
include hS

/-- In a short exact sequence of complexes, the first map is a quasi-isomorphism if and only if
the third term is acyclic. -/
lemma quasiIso_f_iff : _root_.QuasiIso S.f ↔ S.X₃.Acyclic := by
  refine ⟨hS.acyclic_X₃, fun h ↦ (_root_.quasiIso_iff _).2 fun j ↦ ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Epi (HomologicalComplex.homologyMap S.f j) :=
    (hS.homology_exact₂ j).epi_f ((h j).isZero_homology.eq_of_tgt _ _)
  have : Mono (HomologicalComplex.homologyMap S.f j) := by
    by_cases! hj : ∃ i, c.Rel i j
    · obtain ⟨i, hij⟩ := hj
      exact (hS.homology_exact₁ i j hij).mono_g ((h i).isZero_homology.eq_of_src _ _)
    · have := hS.mono_f
      exact mono_homologyMap_of_mono_of_not_rel S.f j hj
  exact isIso_of_mono_of_epi _

/-- In a short exact sequence of complexes, the second map is a quasi-isomorphism in degree `i` as
soon as the first term is exact in degree `i` and in the degree following `i`. -/
lemma quasiIsoAt_g (i : ι) (h₁ : S.X₁.ExactAt i) (h₂ : ∀ j, c.Rel i j → S.X₁.ExactAt j) :
    QuasiIsoAt S.g i := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (HomologicalComplex.homologyMap S.g i) :=
    (hS.homology_exact₂ i).mono_g (h₁.isZero_homology.eq_of_src _ _)
  have : Epi (HomologicalComplex.homologyMap S.g i) := by
    by_cases! hi : ∃ j, c.Rel i j
    · obtain ⟨j, hij⟩ := hi
      exact (hS.homology_exact₃ i j hij).epi_f ((h₂ j hij).isZero_homology.eq_of_tgt _ _)
    · have := hS.epi_g
      exact epi_homologyMap_of_epi_of_not_rel S.g i hi
  exact isIso_of_mono_of_epi _

/-- In a short exact sequence of complexes, the second map is a quasi-isomorphism if and only if
the first term is acyclic. -/
lemma quasiIso_g_iff : _root_.QuasiIso S.g ↔ S.X₁.Acyclic :=
  ⟨hS.acyclic_X₁, fun h ↦ (_root_.quasiIso_iff _).2 fun i ↦ hS.quasiIsoAt_g i (h i) fun j _ ↦ h j⟩

end CategoryTheory.ShortComplex.ShortExact

/-! ### Short exact sequences with an acyclic middle term -/

namespace CategoryTheory.ShortComplex.ShortExact

variable {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)

end CategoryTheory.ShortComplex.ShortExact

/-! ### The connecting map on all cycles at once -/

namespace CategoryTheory.ShortComplex.ShortExact

open HomologicalComplex Limits

variable {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)

end CategoryTheory.ShortComplex.ShortExact

/-! ### Lifting a connecting map along a kernel -/

namespace CategoryTheory.ShortComplex.ShortExact

open HomologicalComplex Limits

variable {S T : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact) (hT : T.ShortExact)
  (e : T.X₂ ≅ S.X₁) (b : S.X₂ ⟶ T.X₃) (hb : e.hom ≫ S.f ≫ b = T.g)

variable (hq : _root_.QuasiIso b)

end CategoryTheory.ShortComplex.ShortExact


/-! ### Anticommutativity of the connecting maps of a `3 × 3` diagram -/

open Limits

namespace ThreeByThree

section

variable {A : Type*} [Category* A] [HasZeroMorphisms A] [HasKernels A]
  (D : ShortComplex (ShortComplex A))

end

section

variable {A : Type*} [Category* A] [Preadditive A] [Balanced A] [HasKernels A]
  (D : ShortComplex (ShortComplex A))

end

variable {A : Type*} [Category* A] [Abelian A] (D : ShortComplex (ShortComplex A))

section

variable {A : Type*} [Category* A] [HasZeroMorphisms A] [HasBinaryBiproducts A] [HasKernels A]
  (D : ShortComplex (ShortComplex A))

end

variable {D}

end ThreeByThree

namespace HomologicalComplex.HomologySequence

end HomologicalComplex.HomologySequence
