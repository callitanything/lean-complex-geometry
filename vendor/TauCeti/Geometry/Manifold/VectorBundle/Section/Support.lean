/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Section/Support.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import Mathlib.Topology.Perfect
public import TauCeti.Topology.OpenPartialHomeomorph.Basic
import TauCeti.Topology.FiberBundle.Separation

/-!
# Compactly supported smooth bundle sections

The support of a bundle section is the closure of its nonzero locus, not the support of its
map into the total space: the zero vector varies with the base point. We define this closed
support on native `ContMDiffSection`, the submodules of sections supported in a prescribed set,
sections vanishing outside a subset of a chart target (`ContMDiffSection.zeroOffInChart`), and
their compactly supported submodule. The latter is the directed supremum of the
fixed-compact stages. These are algebraic carriers; no topology on section spaces is installed
here. Support-preserving linear equivalences preserve both native support submodules.

Nonzero constant scalars from a normed algebra over the base field preserve exact support
(`ContMDiffSection.tsupport_smul_of_normedAlgebra`). Smooth scalar multiplication preserves
support and compact support. A compactly supported
scalar function localizes even a section without compact support, and a cutoff equal to one
on the support acts as the identity. These operations provide the support stages and
localizations used in test sections and their inductive-limit topologies.

For fields of continuous linear maps `η : ∀ x, V x →L[𝕜] G`,
`ContMDiffSection.tsupport_clm_apply_subset` bounds the pairing support by the section support,
and `ContMDiffSection.closure_clm_section_apply_ne_zero_subset` bounds the support of a section of
continuous linear maps evaluated on any field by the support of that section.
`ContMDiffSection.continuousOn_clm_apply` gives continuity of the pairing on a set `U`,
and `ContMDiffSection.continuous_clm_apply_of_tsupport_subset` gives global continuity
when the section is supported in an open `U`. Continuity of the field on `U` means
continuity of total-space evaluation `p ↦ η p.proj p.snd` on `(π F V) ⁻¹' U`.
These lemmas allow arbitrary topological module targets `G`.

The smoothness of multiplication is supplied by Mathlib's `ContMDiff.smul_section`.

Over a base without isolated points, two sections that agree off a point are equal
(`ContMDiffSection.eq_of_forall_ne`), by the pointwise topological statement
`Bundle.apply_eq_of_eventually_nhdsNE`. Any section vanishes off the closure of its nonzero locus
(`Bundle.apply_eq_zero_of_notMem_closure`).
-/

public section

open Set Bundle TopologicalSpace
open scoped Manifold ContDiff Topology

/-- A section vanishes off the closure of its nonzero locus. -/
theorem Bundle.apply_eq_zero_of_notMem_closure {M : Type*} [TopologicalSpace M] {V : M → Type*}
    [∀ x, Zero (V x)] {σ : Π x, V x} {y : M} (hy : y ∉ closure {x | σ x ≠ 0}) : σ y = 0 := by
  by_contra h
  exact hy (subset_closure h)

namespace ContMDiffSection

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω} {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

section Support

variable [∀ x, Zero (V x)]

/-- The closed support of a section: the closure of its nonzero locus in the base. -/
def tsupport (s : Cₛ^n⟮I; F, V⟯) : Set M := closure {x | s x ≠ 0}

/-- The closed support is the closure of the fibrewise nonzero locus. -/
theorem tsupport_def (s : Cₛ^n⟮I; F, V⟯) : s.tsupport = closure {x | s x ≠ 0} := (rfl)

/-- The closed support is closed in the base. -/
theorem isClosed_tsupport (s : Cₛ^n⟮I; F, V⟯) : IsClosed s.tsupport :=
  isClosed_closure

/-- A point where a section is nonzero lies in its closed support. -/
theorem mem_tsupport_of_ne_zero (s : Cₛ^n⟮I; F, V⟯) {x : M} (hx : s x ≠ 0) :
    x ∈ s.tsupport :=
  subset_closure hx

/-- A section vanishes off its closed support. -/
theorem eq_zero_of_notMem_tsupport (s : Cₛ^n⟮I; F, V⟯) {x : M}
    (hx : x ∉ s.tsupport) : s x = 0 :=
  Bundle.apply_eq_zero_of_notMem_closure hx

/-- Containment of closed support in a closed set is equivalent to vanishing outside it. -/
theorem tsupport_subset_iff {s : Cₛ^n⟮I; F, V⟯} {K : Set M} (hK : IsClosed K) :
    s.tsupport ⊆ K ↔ ∀ x ∉ K, s x = 0 := by
  refine ⟨fun h x hx => s.eq_zero_of_notMem_tsupport (fun hs => hx (h hs)), ?_⟩
  intro h
  exact closure_minimal (fun x hx => by by_contra hxK; exact hx (h x hxK)) hK

end Support

section Pairing

variable [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
  {G : Type*} [TopologicalSpace G] [AddCommMonoid G] [Module 𝕜 G]

end Pairing

section NormedAlgebra

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜' (V x)] [VectorBundle 𝕜' F V]

end NormedAlgebra

variable [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

@[simp]
theorem tsupport_zero : (0 : Cₛ^n⟮I; F, V⟯).tsupport = ∅ := by
  simp [tsupport]

/-- Addition cannot enlarge support beyond the union of the two supports. -/
theorem tsupport_add_subset (s t : Cₛ^n⟮I; F, V⟯) :
    (s + t).tsupport ⊆ s.tsupport ∪ t.tsupport := by
  apply (tsupport_subset_iff (s.isClosed_tsupport.union t.isClosed_tsupport)).2
  intro x hx
  simp only [mem_union, not_or] at hx
  simp [s.eq_zero_of_notMem_tsupport hx.1, t.eq_zero_of_notMem_tsupport hx.2]

/-- Constant scalar multiplication does not enlarge support. -/
theorem tsupport_smul_subset (c : 𝕜) (s : Cₛ^n⟮I; F, V⟯) :
    (c • s).tsupport ⊆ s.tsupport := by
  apply (tsupport_subset_iff s.isClosed_tsupport).2
  intro x hx
  simp [s.eq_zero_of_notMem_tsupport hx]

variable (I F n V) in
/-- The submodule of native smooth sections whose closed support lies in `K`. -/
def supportedIn (K : Set M) : Submodule 𝕜 Cₛ^n⟮I; F, V⟯ where
  carrier := {s | s.tsupport ⊆ K}
  zero_mem' := by simp
  add_mem' := fun hs ht => (tsupport_add_subset _ _).trans (union_subset hs ht)
  smul_mem' := fun c _ hs => (tsupport_smul_subset c _).trans hs

@[simp]
theorem mem_supportedIn {K : Set M} {s : Cₛ^n⟮I; F, V⟯} :
    s ∈ supportedIn I F n V K ↔ s.tsupport ⊆ K := Iff.rfl

variable (I F n V) in
/-- The submodule of `C^n` sections vanishing outside `L₀` on the chart target when pulled back
along `c.symm`. -/
def zeroOffInChart (c : OpenPartialHomeomorph M E) (L₀ : Set E) :
    Submodule 𝕜 Cₛ^n⟮I; F, V⟯ where
  carrier := {s | ∀ y ∈ c.target, y ∉ L₀ → s (c.symm y) = 0}
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' := fun hs₁ hs₂ y hyc hyL ↦ by simp [hs₁ y hyc hyL, hs₂ y hyc hyL]
  smul_mem' := fun a _ hs y hyc hyL ↦ by simp [hs y hyc hyL]

/-- Membership in `zeroOffInChart` is vanishing on `c.target \ L₀` along `c.symm`. -/
@[simp]
theorem mem_zeroOffInChart {c : OpenPartialHomeomorph M E} {L₀ : Set E} {s : Cₛ^n⟮I; F, V⟯} :
    s ∈ zeroOffInChart I F n V c L₀ ↔ ∀ y ∈ c.target, y ∉ L₀ → s (c.symm y) = 0 :=
  Iff.rfl

variable (I F n V) in
/-- The submodule of native smooth sections with compact closed support. Its subtype is the
algebraic compact-test carrier, before a test-space topology is chosen. -/
def compactlySupported : Submodule 𝕜 Cₛ^n⟮I; F, V⟯ where
  carrier := {s | IsCompact s.tsupport}
  zero_mem' := by simp
  add_mem' := fun hs ht => (hs.union ht).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_add_subset _ _)
  smul_mem' := fun c _ hs => hs.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_smul_subset c _)

@[simp]
theorem mem_compactlySupported {s : Cₛ^n⟮I; F, V⟯} :
    s ∈ compactlySupported I F n V ↔ IsCompact s.tsupport := Iff.rfl

/-- A section supported in a compact set has compact support. -/
theorem supportedIn_le_compactlySupported {K : Set M} (hK : IsCompact K) :
    supportedIn I F n V K ≤ compactlySupported I F n V :=
  fun s hs => hK.of_isClosed_subset s.isClosed_tsupport hs

/-- Inclusion of a fixed-compact support stage into compactly supported native sections. -/
def ofSupportedIn (K : Compacts M) :
    supportedIn I F n V K →ₗ[𝕜] compactlySupported I F n V :=
  (supportedIn I F n V K).inclusion (supportedIn_le_compactlySupported K.isCompact)

@[simp]
theorem ofSupportedIn_apply (K : Compacts M)
    (s : supportedIn I F n V K) :
    (ofSupportedIn K s : Cₛ^n⟮I; F, V⟯) = s := (rfl)

/-- Forgetting compact support after a stage inclusion is the stage's subtype map. -/
@[simp]
theorem val_comp_ofSupportedIn (K : Compacts M) :
    (Subtype.val ∘ ofSupportedIn K : supportedIn I F n V K → Cₛ^n⟮I; F, V⟯) =
      Subtype.val := (rfl)

/-- Multiplication of sections by a smooth scalar function as a linear map. -/
def smulLinearMap (f : C^n⟮I, M; 𝕜⟯) : Cₛ^n⟮I; F, V⟯ →ₗ[𝕜] Cₛ^n⟮I; F, V⟯ where
  toFun s := ⟨fun x => f x • s x, f.contMDiff.smul_section s.contMDiff⟩
  map_add' s t := by ext x; simp [smul_add]
  map_smul' c s := by ext x; simp [smul_smul, mul_comm]

-- The pointwise action reuses the smoothness proof in `smulLinearMap`.
/-- Scalar-valued `C^n` functions act on `C^n` sections by pointwise multiplication. -/
instance instSMulContMDiffMap : SMul C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; F, V⟯ :=
  ⟨fun f s ↦ smulLinearMap f s⟩

/-- Evaluation of smooth-function multiplication is fibrewise scalar multiplication. -/
@[simp]
theorem smul_apply (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; F, V⟯) (x : M) :
    (f • s) x = f x • s x := (rfl)

/-- The scalar-localization linear map agrees with smooth-function multiplication. -/
@[simp]
theorem smulLinearMap_eq_smul (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; F, V⟯) :
    smulLinearMap f s = f • s := (rfl)

/-- Scalar localization is supported in both the scalar support and the section support. -/
theorem tsupport_smul_function_subset (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; F, V⟯) :
    (f • s).tsupport ⊆ _root_.tsupport f ∩ s.tsupport := by
  apply (tsupport_subset_iff ((_root_.isClosed_tsupport f).inter s.isClosed_tsupport)).2
  intro x hx
  by_cases hf : x ∈ _root_.tsupport f
  · have hs : x ∉ s.tsupport := fun hs => hx ⟨hf, hs⟩
    simp [s.eq_zero_of_notMem_tsupport hs]
  · simp [_root_.image_eq_zero_of_notMem_tsupport hf]

/-- Multiplication by a smooth scalar function does not enlarge the support of a section. -/
theorem tsupport_smul_function_subset_right (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; F, V⟯) :
    (f • s).tsupport ⊆ s.tsupport :=
  (tsupport_smul_function_subset f s).trans inter_subset_right

/-- Smooth multiplication preserves each fixed-support stage. -/
theorem smul_function_mem_supportedIn (f : C^n⟮I, M; 𝕜⟯) {s : Cₛ^n⟮I; F, V⟯}
    {K : Set M} (hs : s ∈ supportedIn I F n V K) :
    f • s ∈ supportedIn I F n V K :=
  (tsupport_smul_function_subset_right f s).trans hs

/-- Smooth multiplication preserves compact support of the section. -/
theorem smul_function_mem_compactlySupported (f : C^n⟮I, M; 𝕜⟯) {s : Cₛ^n⟮I; F, V⟯}
    (hs : s ∈ compactlySupported I F n V) :
    f • s ∈ compactlySupported I F n V :=
  hs.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_function_subset_right f s)

end ContMDiffSection
