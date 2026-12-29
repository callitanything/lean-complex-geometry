/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/TestFunction/PartitionOfUnity.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Postcomp

/-!
# Finite localization of test functions

A test function is a finite sum of tests subordinate to any open cover of its support
(`TestFunction.exists_sum_subordinate`). For a finite cover with a distinguished open set `Z`,
one can separate the piece supported in `Z`
(`TestFunction.exists_add_sum_eq_of_tsupport_subset_biUnion_union`). Consequently, an additive
map on test functions that vanishes locally vanishes globally, even without continuity
(`AddMonoidHom.eq_zero_of_locally_vanishing`).

## Choosing cutoffs

Given a neighbourhood `W` of the support of a test `φ`, one can choose a cutoff equal to one
near its support whose own support still has `W` as a neighbourhood
(`TestFunction.exists_cutoff_of_mem_nhdsSet_tsupport`). Two tests on `Ω` of possibly different
orders have a common cutoff of any order equal to one near the union of their supports
(`TestFunction.exists_eventually_eq_one_nhdsSet_tsupport_union`). A family of tests on different
open sets admits a family of cutoffs equal to one on the respective supports
(`TestFunction.exists_forall_eq_one_of_mem_tsupport`). These results hold in infinite dimension
because every test function is then zero (`TestFunction.eq_zero_of_not_finiteDimensional`).

In finite dimension, let `K ⊆ Ω` be compact and `W` any neighbourhood of `K`. The following
constructions give tests on `Ω` supported in `W`, even when `W` extends outside `Ω`.

* `TestFunction.exists_cutoff_tsupport_subset` gives a real cutoff with values in `[0, 1]` equal
  to one near `K`. For values in a normed real space with `1`, use
  `TestFunction.exists_eventually_eq_one_tsupport_subset`.
* For a singleton, `TestFunction.exists_tsupport_subset_apply_eq` prescribes the value at the
  point. `TestFunction.exists_eqOn_one_tsupport_subset` gives an open neighbourhood of the point
  on which the cutoff is one.

## Dividing and multiplying tests

If `φ` is nonzero and `C^n` at each point of the closed support of a test `ψ`, there is a test
`g` of the same order with `ψ = φ g` pointwise
(`TestFunction.exists_eq_mul_of_tsupport_subset_support`). The proof takes `g = ψ / φ`.
This quotient vanishes locally off the support of `ψ`, so no regularity of `φ` is needed there
(`ContDiff.mul_inv_of_forall_notMem_tsupport`). If `φ` is
itself a test function and `φ x ≠ 0`, applying this to a cutoff supported where `φ` is nonzero
gives a test-function multiple of `φ` equal to one near `x`
(`TestFunction.exists_eventually_eq_one_and_mul_eq`).

Multiplication by a `C^n` scalar function `χ : E → 𝕜` whose closed support meets `Ω` only inside
an open set `U` sends tests on `Ω` to tests on `U`. This is `TestFunction.cutoffCLM`, a continuous
`𝕜`-linear map `𝓓^{n}(Ω, F) →L[𝕜] 𝓓^{n}(U, F)` for the LF topologies. It is used to glue
distributions and currents defined on the members of an open cover.

The decomposition multiplies by a finite smooth partition of unity on the compact support
(`IsCompact.exists_contDiff_tsupport_subset_finset_sum_eq_one`, built from Mathlib's
`SmoothPartitionOfUnity.exists_isSubordinate`), and the cutoff packages
`IsCompact.exists_contDiff_cutoff` as a test function. This is the partition-of-unity localization
of distributions described in Hörmander, *The Analysis of Linear Partial Differential Operators I*,
§2.2 (Localization).
-/

public section

open Set TopologicalSpace Filter
open scoped Distributions ContDiff Topology

namespace TestFunction

section Cutoff

variable {𝕜 E F : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  {Ω U : Opens E} {n : ℕ∞} {χ : E → 𝕜}

end Cutoff

section Localization

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

/-- A test function is a finite sum of test functions supported in members of an open cover
of its topological support. The summands are pointwise no larger in norm than the test function
itself. -/
theorem exists_sum_subordinate (φ : 𝓓^{n}(Ω, F)) {ι : Type*} (U : ι → Set E)
    (hU : ∀ i, IsOpen (U i)) (hcover : tsupport φ ⊆ ⋃ i, U i) :
    ∃ (s : Finset ι) (ψ : s → 𝓓^{n}(Ω, F)),
      (∀ i, tsupport (ψ i) ⊆ U i) ∧ ∑ i, ψ i = φ ∧ ∀ i x, ‖ψ i x‖ ≤ ‖φ x‖ := by
  classical
  by_cases hE : FiniteDimensional ℝ E
  swap
  · exact ⟨∅, isEmptyElim, isEmptyElim, by simp [eq_zero_of_not_finiteDimensional φ hE],
      isEmptyElim⟩
  obtain ⟨s, χ, hχ, hχ0, hχ1, hsum⟩ :=
    φ.hasCompactSupport.isCompact.exists_contDiff_tsupport_subset_finset_sum_eq_one hU hcover
  let ψ : s → 𝓓^{n}(Ω, F) := fun i ↦
    ⟨fun x ↦ χ i x • φ x, ((hχ i).1.of_le (by simp)).smul φ.contDiff,
      φ.hasCompactSupport.smul_left, (tsupport_smul_subset_right _ _).trans φ.tsupport_subset⟩
  refine ⟨s, ψ, fun i ↦ (tsupport_smul_subset_left _ _).trans (hχ i).2.2, ?_, fun i x ↦ ?_⟩
  · ext x
    simp only [sum_apply]
    by_cases hx : x ∈ tsupport φ
    · simp only [ψ, coe_mk, ← Finset.sum_smul, Finset.sum_coe_sort s (fun i ↦ χ i x),
        hsum x hx, one_smul]
    · simp [ψ, image_eq_zero_of_notMem_tsupport hx]
  · -- Each summand is `χ i • φ` with `0 ≤ χ i ≤ 1`.
    have hle : χ i x ≤ 1 := (Finset.single_le_sum (fun j _ ↦ hχ0 j x) i.property).trans (hχ1 x)
    simpa [ψ, norm_smul, abs_of_nonneg (hχ0 i x)] using
      mul_le_of_le_one_left (norm_nonneg (φ x)) hle

end Localization

section FiniteDimensional

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

/-- A compact subset `K` of the domain has a test function with values in `[0, 1]`, equal to one
on a neighbourhood of `K`, whose topological support lies in a given neighbourhood `W` of `K`. -/
theorem exists_cutoff_tsupport_subset {K W : Set E} (hK : IsCompact K) (hKW : W ∈ 𝓝ˢ K)
    (hKΩ : K ⊆ Ω) :
    ∃ χ : 𝓓^{n}(Ω, ℝ), (∀ x, χ x ∈ Icc 0 1) ∧ (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧ tsupport χ ⊆ W := by
  obtain ⟨χ, hχ, hχ01, hχ1, hχc, hχW⟩ := hK.exists_contDiff_cutoff (isOpen_interior.inter Ω.isOpen)
    (subset_inter (subset_interior_iff_mem_nhdsSet.2 hKW) hKΩ)
  refine ⟨⟨χ, hχ.of_le (by simp), hχc, hχW.trans inter_subset_right⟩, ?_⟩
  rw [coe_mk]
  exact ⟨fun x ↦ hχ01 ⟨x, rfl⟩, subset_interior_iff_mem_nhdsSet.1 hχ1,
    hχW.trans (inter_subset_left.trans interior_subset)⟩

/-- A compact subset `K` of the domain has a test function valued in any normed real vector space
with `1`, equal to one on a neighbourhood of `K`, whose topological support lies in a given
neighbourhood `W` of `K`. -/
theorem exists_eventually_eq_one_tsupport_subset {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    [NormedSpace ℝ 𝕜] [One 𝕜] {K W : Set E} (hK : IsCompact K) (hKW : W ∈ 𝓝ˢ K) (hKΩ : K ⊆ Ω) :
    ∃ χ : 𝓓^{n}(Ω, 𝕜), (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧ tsupport χ ⊆ W := by
  obtain ⟨χ, -, hχ1, hχW⟩ := exists_cutoff_tsupport_subset (n := n) hK hKW hKΩ
  let L := ContinuousLinearMap.toSpanSingleton ℝ (1 : 𝕜)
  exact ⟨postcompCLM L χ, hχ1.mono fun x hx ↦ by simp [L, hx],
    (tsupport_postcompCLM_subset L χ).trans hχW⟩

/-- Every compact subset of the domain has a test function with values in `[0, 1]` that is equal
to one on a neighbourhood of it. -/
theorem exists_eventually_eq_one {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ χ : 𝓓^{n}(Ω, ℝ), (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧ ∀ x, χ x ∈ Icc 0 1 := by
  obtain ⟨χ, hχ01, hχ1, -⟩ := exists_cutoff_tsupport_subset (n := n) hK Filter.univ_mem hKΩ
  exact ⟨χ, hχ1, hχ01⟩

/-- Every point of the domain has a test function that is equal to one near it. -/
theorem exists_eventually_eq_one_nhds {x : E} (hx : x ∈ Ω) :
    ∃ χ : 𝓓^{n}(Ω, ℝ), ∀ᶠ y in 𝓝 x, χ y = 1 :=
  (exists_eventually_eq_one isCompact_singleton (singleton_subset_iff.2 hx)).imp fun _ h ↦ by
    simpa only [nhdsSet_singleton] using h.1

/-- Every point `x` of the domain has a test function equal to one on an open neighbourhood
`B ≤ Ω` of `x`. -/
theorem exists_opens_le_forall_eq_one {x : E} (hx : x ∈ Ω) :
    ∃ (χ : 𝓓^{n}(Ω, ℝ)) (B : Opens E), B ≤ Ω ∧ x ∈ B ∧ ∀ y ∈ B, χ y = 1 := by
  obtain ⟨χ, hχ⟩ := exists_eventually_eq_one_nhds (n := n) hx
  obtain ⟨U, hU1, hU, hxU⟩ := eventually_nhds_iff.1 hχ
  exact ⟨χ, ⟨U ∩ Ω, hU.inter Ω.isOpen⟩, fun _ hy ↦ hy.2, ⟨hxU, hx⟩, fun y hy ↦ hU1 y hy.1⟩

/-- Every point of the domain has a test function taking a prescribed value at it and supported
in a given neighbourhood of it. -/
theorem exists_tsupport_subset_apply_eq {x : E} {s : Set E} (hs : s ∈ 𝓝 x) (hx : x ∈ Ω)
    (v : F) : ∃ φ : 𝓓^{n}(Ω, F), tsupport φ ⊆ s ∧ φ x = v := by
  obtain ⟨χ, -, hχ, hχs⟩ := exists_cutoff_tsupport_subset (n := n) (isCompact_singleton (x := x))
    (by rwa [nhdsSet_singleton]) (singleton_subset_iff.2 hx)
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  exact ⟨postcompCLM L χ, (tsupport_postcompCLM_subset L χ).trans hχs,
    by simp [L, hχ.self_of_nhdsSet x rfl]⟩

/-- Every point `x` of the domain has a test function equal to one on an open neighbourhood of `x`
and supported in a given neighbourhood of `x`. -/
theorem exists_eqOn_one_tsupport_subset {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    [One 𝕜] {x : E} {U : Set E} (hU : U ∈ 𝓝 x) (hx : x ∈ Ω) :
    ∃ χ : 𝓓^{n}(Ω, 𝕜), ∃ V, IsOpen V ∧ x ∈ V ∧ EqOn χ 1 V ∧ tsupport χ ⊆ U := by
  obtain ⟨χ, hχ1, hχs⟩ := exists_eventually_eq_one_tsupport_subset (n := n) (𝕜 := 𝕜)
    (isCompact_singleton (x := x)) (by rwa [nhdsSet_singleton]) (singleton_subset_iff.2 hx)
  rw [nhdsSet_singleton] at hχ1
  obtain ⟨V, hV1, hV, hxV⟩ := eventually_nhds_iff.1 hχ1
  exact ⟨χ, V, hV, hxV, hV1, hχs⟩

end FiniteDimensional

section SupportCutoffs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

/-- A test function `φ` has a real cutoff of any order, equal to one near its support and
taking values in `[0, 1]`. Any given neighbourhood `W` of the support of `φ` can be kept as a
neighbourhood of the support of the cutoff, so cutoffs can be nested. -/
theorem exists_cutoff_of_mem_nhdsSet_tsupport {m : ℕ∞} (φ : 𝓓^{m}(Ω, F)) {W : Set E}
    (hW : W ∈ 𝓝ˢ (tsupport φ)) :
    ∃ χ : 𝓓^{n}(Ω, ℝ), (∀ x, χ x ∈ Icc 0 1) ∧ (∀ᶠ x in 𝓝ˢ (tsupport φ), χ x = 1) ∧
      W ∈ 𝓝ˢ (tsupport χ) := by
  by_cases hE : FiniteDimensional ℝ E
  · obtain ⟨χ, hχ01, hχ1, hχW⟩ := exists_cutoff_tsupport_subset (n := n)
      φ.hasCompactSupport.isCompact (isOpen_interior.mem_nhdsSet.2
        (subset_interior_iff_mem_nhdsSet.2 hW)) φ.tsupport_subset
    exact ⟨χ, hχ01, hχ1, subset_interior_iff_mem_nhdsSet.1 hχW⟩
  · exact ⟨0, by simp [eq_zero_of_not_finiteDimensional φ hE]⟩

/-- Two test functions of arbitrary orders on `Ω` have a common cutoff of any order equal to one
on a neighbourhood of the union of their supports. -/
theorem exists_eventually_eq_one_nhdsSet_tsupport_union {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {m₁ m₂ : ℕ∞} (φ : 𝓓^{m₁}(Ω, F)) (ψ : 𝓓^{m₂}(Ω, G)) :
    ∃ χ : 𝓓^{n}(Ω, ℝ), ∀ᶠ x in 𝓝ˢ (tsupport φ ∪ tsupport ψ), χ x = 1 := by
  by_cases hE : FiniteDimensional ℝ E
  · exact (exists_eventually_eq_one (φ.hasCompactSupport.isCompact.union
      ψ.hasCompactSupport.isCompact) (union_subset φ.tsupport_subset ψ.tsupport_subset)).imp
      fun _ h ↦ h.1
  · exact ⟨0, by
      simp [eq_zero_of_not_finiteDimensional φ hE, eq_zero_of_not_finiteDimensional ψ hE]⟩

/-- A test function `ψ` is a test-function multiple of any function `φ` that is nonzero and
`C^n` at each point of the closed support of `ψ`. -/
theorem exists_eq_mul_of_tsupport_subset_support {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {φ : E → 𝕜} {ψ : 𝓓^{n}(Ω, 𝕜)} (hφ : ∀ y ∈ tsupport ψ, ContDiffAt ℝ n φ y)
    (h : tsupport ψ ⊆ Function.support φ) :
    ∃ g : 𝓓^{n}(Ω, 𝕜), ∀ y, ψ y = φ y * g y := by
  have hzero (y : E) (hy : φ y = 0) : y ∉ tsupport ψ := fun hψ ↦ h hψ hy
  refine ⟨⟨fun y ↦ ψ y * (φ y)⁻¹, ψ.contDiff.mul_inv_of_forall_notMem_tsupport hφ hzero,
    ψ.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans ψ.tsupport_subset⟩, fun y ↦ ?_⟩
  simpa only [coe_mk, div_eq_mul_inv] using
    (mul_div_cancel_of_imp' (a := ψ y) (b := φ y) fun hy ↦
      image_eq_zero_of_notMem_tsupport (hzero y hy)).symm

/-- A test function `χ` nonzero at `x` has a test-function multiple equal to one near `x`. -/
theorem exists_eventually_eq_one_and_mul_eq {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {χ : 𝓓^{n}(Ω, 𝕜)} {x : E} (hχx : χ x ≠ 0) :
    ∃ ρ h : 𝓓^{n}(Ω, 𝕜), (∀ᶠ y in 𝓝 x, ρ y = 1) ∧ ∀ y, h y * χ y = ρ y := by
  have : FiniteDimensional ℝ E :=
    (χ.hasCompactSupport.eq_zero_or_finiteDimensional ℝ χ.continuous).resolve_left
      fun h ↦ hχx (congrFun h x)
  obtain ⟨ρ, hρ1, hρ⟩ := exists_eventually_eq_one_tsupport_subset (n := n) (𝕜 := 𝕜)
    (isCompact_singleton (x := x))
    (χ.continuous.isOpen_support.mem_nhdsSet.2 (singleton_subset_iff.2 hχx))
    (singleton_subset_iff.2 (χ.tsupport_subset (subset_tsupport _ hχx)))
  obtain ⟨g, hg⟩ := exists_eq_mul_of_tsupport_subset_support (fun _ _ ↦ χ.contDiff.contDiffAt) hρ
  exact ⟨ρ, g, by rwa [nhdsSet_singleton] at hρ1, fun y ↦ (mul_comm _ _).trans (hg y).symm⟩

end SupportCutoffs

end TestFunction

namespace AddMonoidHom

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommMonoid G] {Ω : Opens E} {n : ℕ∞}

end AddMonoidHom
