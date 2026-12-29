/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Section/Prod.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Module.LinearMap.Index
public import TauCeti.Geometry.Manifold.VectorBundle.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.RingTheory.Derivation.DifferentialOperator

import TauCeti.Algebra.Module.LinearMap.Index

/-!
# Sections of a direct-sum bundle

A section of the direct sum `E₁ ×ᵇ E₂` of two vector bundles is a pair of sections, one of each
summand, and it is smooth exactly when both components are
(`Bundle.contMDiffAt_section_prod_iff`). This file packages the two projections and the two
inclusions of sections,

`fst, snd : Γ(E₁ ×ᵇ E₂) → Γ(E₁), Γ(E₂)` and `inl, inr : Γ(E₁), Γ(E₂) → Γ(E₁ ×ᵇ E₂)`,

as linear maps (`ContMDiffSection.fstLinearMap`, `ContMDiffSection.sndLinearMap`,
`ContMDiffSection.inlLinearMap`, `ContMDiffSection.inrLinearMap`). The bundles are vector bundles
over a field `𝕜'` above the field `𝕜` of the base, such as complex bundles over a real manifold, and
the maps are `𝕜'`-linear. They are induced by fibrewise linear bundle maps, so they commute with
multiplication by `𝕜'`-valued functions (`ContMDiffSection.fstLinearMap_smul_function` and its
analogues); for `𝕜' = 𝕜` they are differential operators of order `0`
(`ContMDiffSection.fstLinearMap_mem_differentialOperators_zero` and its analogues). They
satisfy the identities of the biproduct: `fst (inl s) = s`, `snd (inl s) = 0`, `fst (inr s) = 0`,
`snd (inr s) = s` and `inl ∘ fst + inr ∘ snd = 1`. A section of `E₁ ×ᵇ E₂` is determined by its
two components (`ContMDiffSection.prod_ext`), so the sections of `E₁ ×ᵇ E₂` are the pairs of
sections of `E₁` and `E₂` (`ContMDiffSection.prodLinearEquiv`).

An operator `P : Γ(E₁ ×ᵇ E₂) → Γ(F₁ ×ᵇ F₂)` between direct sums is therefore a `2 × 2` matrix of
operators `Pᵢⱼ : Γ(Eⱼ) → Γ(Fᵢ)`. The operator with matrix `Pᵢⱼ` is
`ContMDiffSection.blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂`, sending `(s₁, s₂)` to
`(P₁₁ s₁ + P₁₂ s₂, P₂₁ s₁ + P₂₂ s₂)`. Its entries are recovered by the projections and inclusions
(`ContMDiffSection.fstLinearMap_comp_blockLinearMap_comp_inlLinearMap` and its analogues), and
every operator is the block operator of its entries
(`ContMDiffSection.blockLinearMap_entries`). Block operators add entrywise and compose by matrix
multiplication (`ContMDiffSection.blockLinearMap_add`,
`ContMDiffSection.blockLinearMap_comp_blockLinearMap`), and a diagonal block operator is the product
of its diagonal entries (`ContMDiffSection.blockLinearMap_zero₁₂_zero₂₁_eq_prodMap`), so its index
is the sum of the indices of its diagonal entries
(`ContMDiffSection.index_blockLinearMap_zero₁₂_zero₂₁`). Operators of this form are the folded
operators of index theory: the operator `[[0, P*], [P, 0]]` on `E₀ ⊕ E₁` built from an operator
`P : Γ(E₀) → Γ(E₁)`, and the operator `d + d*` from the even to the odd terms of an elliptic
complex with two even and two odd terms (longer complexes need iterated block decompositions).

## Main definitions

* `ContMDiffSection.fstLinearMap`, `ContMDiffSection.sndLinearMap`: the components of a section of
  a direct-sum bundle.
* `ContMDiffSection.inlLinearMap`, `ContMDiffSection.inrLinearMap`: the sections `(s, 0)` and
  `(0, s)`.
* `ContMDiffSection.prodLinearEquiv`: the sections of `E₁ ×ᵇ E₂` as pairs of sections of `E₁` and
  `E₂`.
* `ContMDiffSection.blockLinearMap`: the operator between direct sums with a given matrix of
  operators.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace ContMDiffSection

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜']
  {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {I : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedSpace 𝕜' F₁]
  [IsScalarTower 𝕜 𝕜' F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [NormedSpace 𝕜' F₂]
  [IsScalarTower 𝕜 𝕜' F₂] {n : ℕ∞ω}
  {E₁ E₂ : B → Type*} [∀ x, TopologicalSpace (E₁ x)] [∀ x, TopologicalSpace (E₂ x)]
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, Module 𝕜' (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [∀ x, Module 𝕜' (E₂ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₁ E₁] [VectorBundle 𝕜 F₂ E₂]
  [VectorBundle 𝕜' F₁ E₁] [VectorBundle 𝕜' F₂ E₂]

/-! ### Projections and inclusions -/

variable (I F₁ F₂ E₁ E₂ n 𝕜') in
/-- The first component `x ↦ (s x).1` of a section `s` of the direct-sum bundle `E₁ ×ᵇ E₂`, as a
linear map. -/
def fstLinearMap : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; F₁, E₁⟯ where
  toFun s := ⟨fun x ↦ (s x).1, Bundle.Prod.contMDiff_fst.comp s.contMDiff⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (I F₁ F₂ E₁ E₂ n 𝕜') in
/-- The second component `x ↦ (s x).2` of a section `s` of the direct-sum bundle `E₁ ×ᵇ E₂`, as a
linear map. -/
def sndLinearMap : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; F₂, E₂⟯ where
  toFun s := ⟨fun x ↦ (s x).2, Bundle.Prod.contMDiff_snd.comp s.contMDiff⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (I F₁ F₂ E₁ E₂ n 𝕜') in
/-- The section `x ↦ (s x, 0)` of the direct-sum bundle `E₁ ×ᵇ E₂`, for a section `s` of `E₁`, as
a linear map. -/
def inlLinearMap : Cₛ^n⟮I; F₁, E₁⟯ →ₗ[𝕜'] Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯ where
  toFun s := ⟨fun x ↦ (s x, 0), Bundle.Prod.contMDiff_inl.comp s.contMDiff⟩
  map_add' s t := by ext x <;> simp
  map_smul' c s := by ext x <;> simp

variable (I F₁ F₂ E₁ E₂ n 𝕜') in
/-- The section `x ↦ (0, s x)` of the direct-sum bundle `E₁ ×ᵇ E₂`, for a section `s` of `E₂`, as
a linear map. -/
def inrLinearMap : Cₛ^n⟮I; F₂, E₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯ where
  toFun s := ⟨fun x ↦ (0, s x), Bundle.Prod.contMDiff_inr.comp s.contMDiff⟩
  map_add' s t := by ext x <;> simp
  map_smul' c s := by ext x <;> simp

@[simp]
theorem fstLinearMap_apply (s : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯) (x : B) :
    fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s x = (s x).1 :=
  (rfl)

@[simp]
theorem sndLinearMap_apply (s : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯) (x : B) :
    sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s x = (s x).2 :=
  (rfl)

@[simp]
theorem inlLinearMap_apply (s : Cₛ^n⟮I; F₁, E₁⟯) (x : B) :
    inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s x = (s x, 0) :=
  (rfl)

@[simp]
theorem inrLinearMap_apply (s : Cₛ^n⟮I; F₂, E₂⟯) (x : B) :
    inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s x = (0, s x) :=
  (rfl)

/-! ### The biproduct identities -/

@[simp]
theorem fstLinearMap_inlLinearMap (s : Cₛ^n⟮I; F₁, E₁⟯) :
    fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ (inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s) = s :=
  (rfl)

@[simp]
theorem sndLinearMap_inrLinearMap (s : Cₛ^n⟮I; F₂, E₂⟯) :
    sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ (inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s) = s :=
  (rfl)

@[simp]
theorem sndLinearMap_inlLinearMap (s : Cₛ^n⟮I; F₁, E₁⟯) :
    sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ (inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s) = 0 :=
  (rfl)

@[simp]
theorem fstLinearMap_inrLinearMap (s : Cₛ^n⟮I; F₂, E₂⟯) :
    fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ (inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s) = 0 :=
  (rfl)

variable (I F₁ F₂ E₁ E₂ n 𝕜') in
/-- The sections of the direct-sum bundle `E₁ ×ᵇ E₂` are the pairs of sections of `E₁` and `E₂`:
the linear equivalence `s ↦ (fst s, snd s)`, with inverse `(s₁, s₂) ↦ inl s₁ + inr s₂`. -/
def prodLinearEquiv : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯ ≃ₗ[𝕜'] Cₛ^n⟮I; F₁, E₁⟯ × Cₛ^n⟮I; F₂, E₂⟯ :=
  .ofLinearMap ((fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂).prod (sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂))
    ((inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂).coprod (inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂))
    (by ext p x <;> simp) (by ext s x <;> simp)

@[simp]
theorem prodLinearEquiv_apply (s : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯) :
    prodLinearEquiv 𝕜' I F₁ F₂ n E₁ E₂ s =
      (fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s, sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s) :=
  (rfl)

@[simp]
theorem prodLinearEquiv_symm_apply (p : Cₛ^n⟮I; F₁, E₁⟯ × Cₛ^n⟮I; F₂, E₂⟯) :
    (prodLinearEquiv 𝕜' I F₁ F₂ n E₁ E₂).symm p =
      inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂ p.1 + inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂ p.2 :=
  (rfl)

/-! ### Multiplication by functions -/

section SMulFunction

variable [ContMDiffRing 𝓘(𝕜, 𝕜') n 𝕜'] (f : C^n⟮I, B; 𝓘(𝕜, 𝕜'), 𝕜'⟯)

end SMulFunction

/-! ### Operators of order zero -/

/-! ### Operators between direct sums -/

section Block

variable {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁] [NormedSpace 𝕜' G₁]
  [IsScalarTower 𝕜 𝕜' G₁]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace 𝕜 G₂] [NormedSpace 𝕜' G₂]
  [IsScalarTower 𝕜 𝕜' G₂]
  {Z₁ Z₂ : B → Type*} [∀ x, TopologicalSpace (Z₁ x)] [∀ x, TopologicalSpace (Z₂ x)]
  [∀ x, AddCommGroup (Z₁ x)] [∀ x, Module 𝕜 (Z₁ x)] [∀ x, Module 𝕜' (Z₁ x)]
  [∀ x, AddCommGroup (Z₂ x)] [∀ x, Module 𝕜 (Z₂ x)] [∀ x, Module 𝕜' (Z₂ x)]
  [TopologicalSpace (TotalSpace G₁ Z₁)] [TopologicalSpace (TotalSpace G₂ Z₂)]
  [FiberBundle G₁ Z₁] [FiberBundle G₂ Z₂] [VectorBundle 𝕜 G₁ Z₁] [VectorBundle 𝕜 G₂ Z₂]
  [VectorBundle 𝕜' G₁ Z₁] [VectorBundle 𝕜' G₂ Z₂]

variable (P₁₁ : Cₛ^n⟮I; F₁, E₁⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₁, Z₁⟯)
  (P₁₂ : Cₛ^n⟮I; F₂, E₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₁, Z₁⟯)
  (P₂₁ : Cₛ^n⟮I; F₁, E₁⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₂, Z₂⟯)
  (P₂₂ : Cₛ^n⟮I; F₂, E₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₂, Z₂⟯)

end Block

end ContMDiffSection
