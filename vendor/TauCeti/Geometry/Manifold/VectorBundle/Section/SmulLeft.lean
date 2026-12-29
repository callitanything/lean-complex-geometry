/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Section/SmulLeft.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
public import TauCeti.Analysis.Distribution.SmulLeft
public import TauCeti.Analysis.Distribution.Restriction
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Multiplication of bundle tests and their functionals by smooth functions

Let `V → M` be a smooth real vector bundle and `f` a smooth real function on `M`. Multiplying a
bundle test `s` by `f` gives the bundle test `x ↦ f x • s x`, and this is a continuous linear map
for the test topology (`TauCeti.BundleTest.smulLeftCLM`). Its transpose sends a continuous linear
functional `T` on bundle tests to the functional `f T : s ↦ T (f s)`
(`TauCeti.BundleTest.smulLeftDualCLM`). For a distributional section `u` of a bundle
(`TauCeti.BundleDistribution`) this is the product `f u`: on a section `u` the pairing with a test
is the integral of the density `x ↦ s x (u x)`, and moving `f` from `s` to `u` does not change
it. Multiplication by cutoff functions is how distributions on manifolds are localized.

In a smooth chart `c` with a frame `t` over its source, multiplication by `f` is multiplication by
`f ∘ c⁻¹` in coordinates. Since `f ∘ c⁻¹` is only defined on the chart target, the statements use
a smooth function `g` on the model space agreeing with it where it matters: the chart extension of
a test function `φ` multiplied by `f` is the chart extension of `g φ` when `g = f ∘ c⁻¹` on the
support of `φ` (`Bundle.Trivialization.smulLeftCLM_chartTestCLM`), and over an open set `B` on
which `g = f ∘ c⁻¹`, the local representative of `f T` is `g` times the local representative of
`T` (`Bundle.Trivialization.restrictCLM_chartDistributionCLM_smulLeftDualCLM`). Near every point
of the chart target such a `g` exists
(`Bundle.Trivialization.exists_forall_restrictCLM_chartDistributionCLM_smulLeftDualCLM`). This is
how regularity properties of `f T` are read off from those of `T` chart by chart.

## Main declarations

* `TauCeti.BundleTest.smulLeftCLM`: multiplication of bundle tests by a smooth function, and
  `TauCeti.BundleTest.sum_smulLeftCLM_eq_self`: a test is the sum of its products with finitely
  many functions whose sum is one on its support, and
  `TauCeti.BundleTest.smulLeftCLM_eq_self_of_forall_ne_zero`: a function equal to one wherever a
  test does not vanish fixes it, and
  `TauCeti.BundleTest.smulLeftCLM_comp_comp_smulLeftCLM_eq_zero`: an operator cut off by functions
  supported where it vanishes is zero, and
  `TauCeti.BundleTest.smulLeftCLM_comp_comp_smulLeftCLM_eq_zero_of_disjoint`: a local operator cut
  off by functions with disjoint supports is zero.
* `TauCeti.BundleTest.smulLeftDualCLM`: the product `f T` of a functional on bundle tests with a
  smooth function, and `TauCeti.BundleTest.smulLeftDualCLM_delta`: `f δ_x ℓ = f(x) δ_x ℓ`.
* `Bundle.Trivialization.smulLeftCLM_chartTestCLM`,
  `Bundle.Trivialization.smulLeftCLM_chartTestCLM_congr`: multiplication of chart extensions of
  test functions.
* `Bundle.Trivialization.restrictCLM_chartDistributionCLM_smulLeftDualCLM`,
  `Bundle.Trivialization.exists_forall_restrictCLM_chartDistributionCLM_smulLeftDualCLM`: the local
  representative of `f T`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §2.1 (multiplication of distributions by smooth functions) and §6.3
  (distributions on manifolds).
-/

public noncomputable section

open Bundle Set Function TopologicalSpace ContMDiffSection ContinuousLinearMap
open scoped ContDiff Manifold Distributions CompactConvergenceCLM

namespace TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]

/-! ### Multiplication of tests -/

/-- Multiplication of bundle tests by a smooth real function `f`, sending a test `s` to the test
`x ↦ f x • s x`, as a continuous linear map for the test topology. -/
def smulLeftCLM (f : C^∞⟮I, M; ℝ⟯) : BundleTest I F V →L[ℝ] BundleTest I F V where
  toLinearMap := (ofCompactlySupported I F V).toLinearMap ∘ₗ
    (smulLinearMap f).restrict (fun _ hs ↦ smul_function_mem_compactlySupported f hs) ∘ₗ
    (ofCompactlySupported I F V).symm.toLinearMap
  cont := by
    let := frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x)
      (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
    refine (continuous_iff_continuous_comp _).2 fun K ↦ ?_
    -- Multiplication by `f` maps the stage of sections supported in `K` to itself, continuously
    -- for the frame topology.
    refine ((continuous_ofSupportedIn K).comp
      (((continuous_smul_function_frameTopology _ _ _ f).comp continuous_subtypeVal).subtype_mk
        fun s ↦ smul_function_mem_supportedIn f s.property)).congr fun s ↦ ?_
    simp [LinearMap.restrict_apply, Subtype.ext_iff]

@[simp]
theorem smulLeftCLM_apply (f : C^∞⟮I, M; ℝ⟯) (s : BundleTest I F V) (x : M) :
    smulLeftCLM f s x = f x • s x := by
  simp [smulLeftCLM, LinearMap.restrict_apply]

/-- A bundle test is the sum of its products with finitely many functions whose sum is one on its
support. -/
theorem sum_smulLeftCLM_eq_self {κ : Type*} (t : Finset κ) {χ : κ → C^∞⟮I, M; ℝ⟯}
    {s : BundleTest I F V} (hs : ∀ x ∈ closure {x | s x ≠ 0}, ∑ k ∈ t, χ k x = 1) :
    ∑ k ∈ t, smulLeftCLM (χ k) s = s := by
  ext x
  rw [sum_apply]
  by_cases hx : x ∈ closure {x | s x ≠ 0}
  · simp_rw [smulLeftCLM_apply, ← Finset.sum_smul, hs x hx, one_smul]
  · simp [Bundle.apply_eq_zero_of_notMem_closure hx]

section Local

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U : N → Type*} [∀ y, AddCommGroup (U y)] [∀ y, Module ℝ (U y)]
  [∀ y, TopologicalSpace (U y)] [TopologicalSpace (TotalSpace G U)]
  [FiberBundle G U] [VectorBundle ℝ G U] [ContMDiffVectorBundle ∞ G U J]

end Local

section Disjoint

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U : M → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
  [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace G U)]
  [FiberBundle G U] [VectorBundle ℝ G U] [ContMDiffVectorBundle ∞ G U I]

end Disjoint

/-! ### Multiplication of functionals -/

section Dual

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousConstSMul ℝ W]

end Dual

end TauCeti.BundleTest

/-! ### Multiplication in charts -/

namespace Bundle.Trivialization

open TauCeti TauCeti.BundleTest

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
  (c : OpenPartialHomeomorph M E)
  (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hct : c.source ⊆ t.baseSet)
  {g : E → ℝ}

variable [FiniteDimensional ℝ F] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

end Bundle.Trivialization
