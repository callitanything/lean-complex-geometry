/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Section/Module.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Topology.VectorBundle.Pullback

/-!
# The smooth-function module of bundle sections

The native `ContMDiffSection` carrier is a module over scalar-valued `ContMDiffMap`s,
with pointwise multiplication. This extends its vector-space structure: constant functions
act by the original scalar action, and the two actions form a scalar tower and commute. The
coercion to functions takes finite sums to pointwise sums (`ContMDiffSection.coe_sum`).
These structures allow function-linear maps on sections, in particular tensorial bundle
operators, to be expressed using the usual `LinearMap` API. The points of `M` separate sections
modulo the kernels of evaluation (`ContMDiffSection.eq_zero_of_forall_mem_ker_evalAlgHom_smul_top`),
as needed by the algebraic theory of differential operators between modules of sections.

For `m ≤ n`, every `Cⁿ` section is a `Cᵐ` section (`ContMDiffSection.ofLE`), linearly over the
ground field and injectively (`ContMDiffSection.ofLE_injective`).

Pullback along a `C^n` map takes values in the pullback bundle. It is linear over the
ground field and intertwines multiplication with composition of scalar functions, so it is
semilinear over the pullback of functions (`ContMDiffSection.pullbackSemilinearMap`).
Restriction to an open subset is pullback along its inclusion. No finite-dimensionality,
compactness, or boundary assumption is needed, and the construction works at every
differentiability order.

More generally, for a normed field extension `𝕜 ⊆ 𝕜'`, the sections of a `𝕜'`-vector bundle over
a `𝕜`-manifold form a module over the `𝕜'`-valued functions
(`ContMDiffSection.instModuleContMDiffMapOfNormedAlgebra`). This action extends the `𝕜`-valued
function action and the `𝕜'`-scalar action through constant functions, and commutes with pullback
and restriction. For `𝕜 = ℝ` and `𝕜' = ℂ` it makes the sections of a complex bundle over a real
manifold a module over the complex-valued functions.

A `C^n` bundle map `φ : V₁ → V₂` over the identity acts on `C^n` sections linearly over the `C^n`
functions (`ContMDiffSection.clmApplyLinearMap`).
-/

public section

noncomputable section

open Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace ContMDiffSection

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω} {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

section Module

variable [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

/-- Sections form a module over the ring of scalar-valued functions of the same regularity. -/
instance instModuleContMDiffMap : Module C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; F, V⟯ where
  smul_add f s t := by ext x; simp [smul_add]
  add_smul f g s := by ext x; simp [add_smul]
  mul_smul f g s := by ext x; simp [mul_smul]
  one_smul s := by ext x; simp
  zero_smul s := by ext x; simp
  smul_zero f := by ext x; simp

/-- Ground-field scalars and smooth scalar functions form a tower on sections. -/
instance instIsScalarTowerContMDiffMap : IsScalarTower 𝕜 C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; F, V⟯ where
  smul_assoc c f s := by ext x; simp [mul_smul]

/-- The coercion of a finite sum of sections is the pointwise sum. -/
@[simp]
theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → Cₛ^n⟮I; F, V⟯) :
    ⇑(∑ i ∈ s, f i) = ∑ i ∈ s, ⇑(f i) :=
  map_sum (coeAddHom I F n V) f s

variable (I F n V) in
/-- Evaluation of sections at a point as a ground-field linear map. -/
def evalLinearMap (x : M) : Cₛ^n⟮I; F, V⟯ →ₗ[𝕜] V x where
  toFun s := s x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem evalLinearMap_apply (x : M) (s : Cₛ^n⟮I; F, V⟯) : evalLinearMap I F n V x s = s x :=
  (rfl)

end Module

section Pullback

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]

section

variable [∀ x, Nonempty (V x)]

end

variable [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

end Pullback

section Restriction

variable [∀ x, Nonempty (V x)]

end Restriction

variable [∀ x, AddCommGroup (V x)]

variable [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

/-! ### Functions with values in a normed algebra -/

section NormedAlgebra

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜']
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
  {n : ℕ∞ω} {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜' (V x)] [VectorBundle 𝕜' F V]

/-- Functions with values in a normed algebra `𝕜'` act by pointwise multiplication on the
sections of a `𝕜'`-vector bundle over a `𝕜`-manifold. When `𝕜' = 𝕜`,
`ContMDiffSection.instSMulContMDiffMap` takes precedence; both actions are pointwise. -/
instance (priority := low) instSMulContMDiffMapOfNormedAlgebra :
    SMul C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯ Cₛ^n⟮I; F, V⟯ :=
  ⟨fun f s ↦ ⟨fun x ↦ f x • s x, f.contMDiff.smul_totalSpace s.contMDiff⟩⟩

/-- Evaluation of the `𝕜'`-valued function action is fibrewise scalar multiplication. -/
@[simp]
theorem smul_apply_of_normedAlgebra (f : C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯) (s : Cₛ^n⟮I; F, V⟯) (x : M) :
    (f • s) x = f x • s x := (rfl)

/-- Constant `𝕜'`-scalars commute with `𝕜'`-valued functions acting on sections. -/
instance instSMulCommClassContMDiffMapOfNormedAlgebra :
    SMulCommClass 𝕜' C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯ Cₛ^n⟮I; F, V⟯ where
  smul_comm c f s := by ext x; simp [smul_comm c (f x)]

/-- A constant `𝕜'`-valued function acts on sections by its value. -/
@[simp]
theorem const_smul_of_normedAlgebra (c : 𝕜') (s : Cₛ^n⟮I; F, V⟯) :
    (ContMDiffMap.const c : C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯) • s = c • s :=
  ext fun _ ↦ (rfl)

/-- Multiplication by a `𝕜'`-valued function is supported in both the support of the function and
that of the section. -/
theorem tsupport_smul_function_subset_of_normedAlgebra (f : C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯)
    (s : Cₛ^n⟮I; F, V⟯) : (f • s).tsupport ⊆ _root_.tsupport f ∩ s.tsupport := by
  refine (tsupport_subset_iff ((_root_.isClosed_tsupport f).inter s.isClosed_tsupport)).2
    fun x hx ↦ ?_
  by_cases hf : x ∈ _root_.tsupport f
  · simp [s.eq_zero_of_notMem_tsupport fun hs ↦ hx ⟨hf, hs⟩]
  · simp [_root_.image_eq_zero_of_notMem_tsupport hf]

section Pullback

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]

end Pullback

variable [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

/-- The sections of a `𝕜'`-vector bundle over a `𝕜`-manifold form a module over the ring of
`𝕜'`-valued functions of the same regularity. -/
instance (priority := low) instModuleContMDiffMapOfNormedAlgebra [ContMDiffRing 𝓘(𝕜, 𝕜') n 𝕜'] :
    Module C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯ Cₛ^n⟮I; F, V⟯ where
  one_smul s := by ext x; simp
  mul_smul f g s := by ext x; simp [mul_smul]
  smul_zero f := by ext x; simp
  smul_add f s t := by ext x; simp [smul_add]
  add_smul f g s := by ext x; simp [add_smul]
  zero_smul s := by ext x; simp

/-- Ground-field scalars, acting on `𝕜'`-valued functions, and these functions form a tower on
sections. -/
instance instIsScalarTowerContMDiffMapOfNormedAlgebra [ContMDiffRing 𝓘(𝕜, 𝕜') n 𝕜']
    [∀ x, IsScalarTower 𝕜 𝕜' (V x)] :
    IsScalarTower 𝕜 C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯ Cₛ^n⟮I; F, V⟯ where
  smul_assoc c f s := by ext x; simp

end NormedAlgebra

section BundleMap

variable {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] {V₁ V₂ : M → Type*}
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul 𝕜 (V₂ x)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]

end BundleMap

end ContMDiffSection
