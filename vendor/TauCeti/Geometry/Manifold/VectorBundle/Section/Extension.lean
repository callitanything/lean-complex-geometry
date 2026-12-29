/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Section/Extension.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.BumpFunction
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Global sections with a prescribed value

Let `V` be a `C^n` real vector bundle, `n ≤ ∞`, over a finite-dimensional Hausdorff `C^n`
manifold. Every vector in `V` is the value of a global `C^n` section. This lets tensorial
operations on globally `C^n` sections define maps on individual fibres. The section
`FiberBundle.contMDiffExtend I F v` cuts off Mathlib's `FiberBundle.extend F v`, which is constant
in the trivialization at the base point of `v` on its base set, with a smooth bump function
supported in that base set, the same one for every vector of the fibre
(`FiberBundle.exists_contMDiffExtend_eq_smul`); it does not depend on `n`. It agrees with
`FiberBundle.extend F v` near the base point, its closed support is compact and lies in that base
set, distinct vectors of a fibre give distinct sections, and in a vector bundle it is linear in `v`
(`FiberBundle.contMDiffExtendₗ`), continuously so at each point (`FiberBundle.contMDiffExtendL`).
Equivalently, evaluation of global `C^n` sections at a point is surjective.

For applications requiring a linear family of global sections agreeing with the constant-coordinate
local sections of `FiberBundle.trivializationAt F V x` near `x`, `ContMDiffSection.liftModel`
composes `FiberBundle.contMDiffExtendₗ` with `(FiberBundle.trivializationAt F V x).symmL ℝ x`.

Every fibre vector is moreover the value of a compactly supported `C^n` section supported in any
prescribed neighbourhood of its base point
(`ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset`): a global `C^n` section with that
value, cut off by a smooth bump function. More generally, any section that is `C^n` (`n ≤ ∞`) on a
neighbourhood `U` of a compact set `K` extends to a global compactly supported `C^n` section
agreeing with it near `K` and supported in `U`
(`ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset`). In a fixed bundle
trivialization one can prescribe the coordinate function near `K`
(`Bundle.Trivialization.exists_contMDiffSection_snd_eventuallyEq`). On functions supported in `K`
acting fibrewise, a section may therefore be replaced by one with compact support
(`IsCompact.exists_isCompact_tsupport_forall_smul_eq`). In the same way, a `C^n`
section over an open subset, multiplied by a `C^n` function with compact closed support in that
subset and extended by zero, gives a global compactly supported `C^n` section supported in the
subset and agreeing with it wherever the function is `1`
(`ContMDiffSection.exists_isCompact_tsupport_subset_eq_of_eq_one_of_opens`). With bump functions,
such a section agrees near each point of the subset with a global `C^n` section
(`ContMDiffSection.exists_eventually_eq_of_opens`), and a choice of such a global section is
`ContMDiffSection.extendAt`. Sums and multiples of such extensions agree near the point with the
corresponding sums and multiples over the subset (`ContMDiffSection.eventually_add_eq_of_opens`,
`ContMDiffSection.eventually_smul_eq_of_opens`,
`ContMDiffSection.eventually_smul_function_eq_of_opens`). Such a section even agrees near each
compact subset of the open subset with a global compactly supported `C^n` section whose closed
support lies in the open subset
(`ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset_of_opens`).
-/

public section

open Bundle
open scoped ContDiff Manifold Topology

namespace FiberBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M]
  (F : Type*) {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]

section Construction

variable [TopologicalSpace F] [∀ x, Zero (V x)] [FiberBundle F V]

/-- A global section of `V` through the fibre vector `v : V x`: Mathlib's `FiberBundle.extend F v`,
which is constant in the trivialization at `x` on its base set, cut off by a smooth bump function
supported in that base set. When `ℝ` acts on the fibres by a multiplicative action it takes the
value `v` at `x` (`FiberBundle.contMDiffExtend_apply_self`), and in a `C^n` vector bundle over a
`C^n` manifold, `n ≤ ∞`, it is `C^n` (`FiberBundle.contMDiff_contMDiffExtend`). -/
noncomputable def contMDiffExtend [∀ x, SMul ℝ (V x)] {x : M} (v : V x) : Π y : M, V y :=
  (((SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 <|
    (trivializationAt F V x).open_baseSet.mem_nhds <| mem_baseSet_trivializationAt F V x).choose :
      M → ℝ) • extend F v

variable (V) in
/-- `FiberBundle.contMDiffExtend I F v` is `FiberBundle.extend F v` times one smooth bump function,
centred at the base point `x` of `v`, supported in the base set of the trivialization at `x`, and
the same for every `v : V x`. -/
theorem exists_contMDiffExtend_eq_smul [∀ x, SMul ℝ (V x)] (x : M) :
    ∃ ρ : SmoothBumpFunction I x, tsupport ρ ⊆ (trivializationAt F V x).baseSet ∧
      ∀ v : V x, contMDiffExtend I F v = (ρ : M → ℝ) • extend F v := by
  have hρ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 <|
    (trivializationAt F V x).open_baseSet.mem_nhds <| mem_baseSet_trivializationAt F V x
  exact ⟨hρ.choose, hρ.choose_spec.2, fun _ ↦ rfl⟩

/-- `FiberBundle.contMDiffExtend I F v` takes the value `v` at the base point of `v`. -/
@[simp]
theorem contMDiffExtend_apply_self [∀ x, MulAction ℝ (V x)] {x : M} (v : V x) :
    contMDiffExtend I F v x = v := by
  simp [contMDiffExtend]

variable [∀ x, SMulWithZero ℝ (V x)]

end Construction

variable [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

section Linear

/- `contMDiffExtendₗ I F V x v` is `contMDiffExtend I F v` by definition (`contMDiffExtendₗ_apply`),
so the linearity lemmas below are those of the linear map `contMDiffExtendₗ I F V x`. -/

end Linear

/-- In a `C^n` vector bundle over a `C^n` manifold, `n ≤ ∞`,
`FiberBundle.contMDiffExtend I F v` is a global `C^n` section. -/
theorem contMDiff_contMDiffExtend {n : ℕ∞ω} [ENat.LEInfty n] [IsManifold I n M]
    [ContMDiffVectorBundle n F V I] {x : M} (v : V x) :
    CMDiff n (T% (contMDiffExtend I F v)) := by
  obtain ⟨ρ, hρs, hρ⟩ := exists_contMDiffExtend_eq_smul I F V x
  rw [hρ]
  refine (SmoothBumpFunction.contMDiff_of_isManifold ρ).contMDiffOn.smul_section_of_tsupport
    (trivializationAt F V x).open_baseSet hρs ?_
  rw [(trivializationAt F V x).contMDiffOn_section_baseSet_iff]
  exact (contMDiffOn_const (c := (trivializationAt F V x ⟨x, v⟩).2)).congr fun y hy ↦ by
    simp [extend, hy]

/-- In a `C^n` vector bundle over a `C^n` manifold, `n ≤ ∞`, every fibre vector is the value of a
global `C^n` section. The fibre need not be finite-dimensional, and the base need not be compact or
boundaryless. -/
theorem exists_contMDiff_section_eq (n : ℕ∞ω) [ENat.LEInfty n] [IsManifold I n M]
    [ContMDiffVectorBundle n F V I] {x : M} (v : V x) :
    ∃ s : Π y : M, V y, CMDiff n (T% s) ∧ s x = v :=
  ⟨contMDiffExtend I F v, contMDiff_contMDiffExtend I F v, contMDiffExtend_apply_self I F v⟩

end FiberBundle

namespace ContMDiffSection

section Surjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- In a `C^n` vector bundle over a `C^n` manifold, `n ≤ ∞`, evaluation of `C^n` sections at a
point is surjective: every fibre vector is the value of a global `C^n` section. -/
theorem evalLinearMap_surjective (n : ℕ∞ω) [ENat.LEInfty n] [IsManifold I n M]
    [ContMDiffVectorBundle n F V I] (x : M) :
    Function.Surjective (evalLinearMap I F n V x) := fun v ↦ by
  obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq I F n v
  exact ⟨⟨s, hs⟩, by simpa using hsx⟩

section LiftModel

open scoped Topology

end LiftModel

end Surjective

section CompactSupport

open Set
open scoped Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω} [ENat.LEInfty n]
  [IsManifold I n M]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle n F V I]

end CompactSupport

section OpensGerm

open scoped Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {U : TopologicalSpace.Opens M}

end OpensGerm

section LocalExtension

open Set
open scoped Topology

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}
  [ENat.LEInfty n] {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- Every section `s` that is `C^n` (`n ≤ ∞`) on a neighbourhood `U` of a compact set `K`
extends to a global compactly supported `C^n` section agreeing with `s` on a neighbourhood of `K`
and with closed support contained in `U`. -/
theorem exists_eventuallyEq_isCompact_tsupport_subset {K U : Set M} (hK : IsCompact K)
    (hU : U ∈ 𝓝ˢ K) {s : ∀ x, V x} (hs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) n (T% s) U) :
    ∃ s' : Cₛ^n⟮I; F, V⟯,
      (∀ᶠ x in 𝓝ˢ K, s' x = s x) ∧ IsCompact s'.tsupport ∧ s'.tsupport ⊆ U := by
  obtain ⟨σ, hσ, hσ1, hσc, hσU, -⟩ := hK.exists_contMDiff_one_nhds_tsupport_subset I
    isOpen_interior (subset_interior_iff_mem_nhdsSet.2 hU)
  let s' : Cₛ^n⟮I; F, V⟯ :=
    ⟨σ • s, (hσ.of_le ENat.LEInfty.out).contMDiffOn.smul_section_of_tsupport
      isOpen_interior hσU (hs.mono interior_subset)⟩
  have hs'σ : s'.tsupport ⊆ _root_.tsupport σ :=
    (tsupport_subset_iff (_root_.isClosed_tsupport _)).2 fun x hx ↦ by
      simp [s', image_eq_zero_of_notMem_tsupport hx]
  exact ⟨s', hσ1.mono fun x hx ↦ by simp [s', hx],
    hσc.isCompact.of_isClosed_subset s'.isClosed_tsupport hs'σ,
    hs'σ.trans (hσU.trans interior_subset)⟩

/-- **Cutting off a section near a compact set.** For a compact set `K` and a `C^n` section `h`
(`n ≤ ∞`) there is a `C^n` section `h'` with compact support such that `f • h = f • h'` for
every `C^n` function `f` with values in a nontrivially normed field `𝕜` that is a normed
`ℝ`-algebra (e.g. `ℂ`), acting fibrewise, that is supported in `K`. The section `h'` is built
by `ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset` to agree with `h` near
`K`; only the identity `f • h = f • h'` is recorded. -/
theorem _root_.IsCompact.exists_isCompact_tsupport_forall_smul_eq (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V] {K : Set M} (hK : IsCompact K)
    (h : Cₛ^n⟮I; F, V⟯) :
    ∃ h' : Cₛ^n⟮I; F, V⟯, IsCompact h'.tsupport ∧
      ∀ f : C^n⟮I, M; 𝓘(ℝ, 𝕜), 𝕜⟯, _root_.tsupport f ⊆ K → f • h = f • h' := by
  obtain ⟨h', hh', hc, -⟩ := exists_eventuallyEq_isCompact_tsupport_subset hK
    Filter.univ_mem h.contMDiff.contMDiffOn
  refine ⟨h', hc, fun f hf ↦ ?_⟩
  ext x
  by_cases hx : x ∈ _root_.tsupport f
  · simp only [smul_apply_of_normedAlgebra, hh'.self_of_nhdsSet x (hf hx)]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end LocalExtension

end ContMDiffSection
