/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/TestFunction/Postcomp.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.TestFunction

/-!
# Changing the coefficient space of test functions

A continuous linear equivalence of coefficient spaces induces a continuous linear equivalence
of native test-function spaces. Postcomposition with a continuous linear map can only shrink the
support (`TestFunction.tsupport_postcompCLM_subset`), and postcomposition with an injective one, in
particular with an equivalence, preserves it exactly
(`TestFunction.tsupport_postcompCLM_of_injective`). Postcomposition with any continuous linear map
commutes with extension to a larger open domain (`TestFunction.postcompCLM_monoCLM`) and with
reading a function supported in a compact set as a test function
(`TestFunction.postcompCLM_ofSupportedIn`). Continuity uses Mathlib's `TestFunction.postcompCLM`,
hence the native locally convex inductive-limit topology.

For complex test functions, postcomposition with the real and imaginary parts `Complex.reCLM` and
`Complex.imCLM` gives real test functions. This file records how these parts transform under
complex scalars, that they recover a real test function viewed as a complex one through
`Complex.ofRealCLM`, whose values are computed by `TestFunction.postcompCLM_ofRealCLM_apply`,
and that a complex test function is `Re φ + i Im φ`.
-/

public section

namespace TestFunction

open scoped Distributions

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 F] [IsScalarTower ℝ 𝕜 G]
  {Ω Ω' : TopologicalSpace.Opens E} {n : ℕ∞}

/-- A change of coefficient space acts on test functions by pointwise postcomposition. -/
noncomputable def postcompCLE (e : F ≃L[𝕜] G) :
    𝓓^{n}(Ω, F) ≃L[𝕜] 𝓓^{n}(Ω, G) where
  toLinearEquiv :=
    { toFun := TestFunction.postcompCLM e.toContinuousLinearMap
      invFun := TestFunction.postcompCLM e.symm.toContinuousLinearMap
      left_inv := by intro φ; ext x; simp
      right_inv := by intro φ; ext x; simp
      map_add' := map_add _
      map_smul' := map_smul _ }
  continuous_toFun := (TestFunction.postcompCLM e.toContinuousLinearMap).continuous
  continuous_invFun := (TestFunction.postcompCLM e.symm.toContinuousLinearMap).continuous

/-- The underlying continuous linear map is Mathlib's coefficient postcomposition map. -/
@[simp]
theorem coe_postcompCLE (e : F ≃L[𝕜] G) :
    (TestFunction.postcompCLE (Ω := Ω) (n := n) e :
      𝓓^{n}(Ω, F) →L[𝕜] 𝓓^{n}(Ω, G)) = TestFunction.postcompCLM e.toContinuousLinearMap := by
  rfl

/-- Postcomposition with a continuous linear map can only shrink the topological support. -/
theorem tsupport_postcompCLM_subset (T : F →L[𝕜] G) (φ : 𝓓^{n}(Ω, F)) :
    tsupport (postcompCLM T φ) ⊆ tsupport φ := by
  rw [postcompCLM_apply]
  exact tsupport_comp_subset (map_zero T) φ

/-- Postcomposition with a continuous linear map commutes with extension and lowering
regularity, including the zero-map case of `monoCLM` when the domains or orders are
incompatible. -/
theorem postcompCLM_monoCLM (T : F →L[𝕜] G) {m : ℕ∞} (φ : 𝓓^{n}(Ω, F)) :
    postcompCLM T (monoCLM 𝕜 (Ω₂ := Ω') (n₂ := m) φ) =
      monoCLM 𝕜 (Ω₂ := Ω') (n₂ := m) (postcompCLM T φ) := by
  ext x
  by_cases h : m ≤ n ∧ Ω ≤ Ω' <;> simp [h]

section Complex

open Complex

theorem postcompCLM_reCLM_smul (c : ℂ) (φ : 𝓓^{n}(Ω, ℂ)) :
    postcompCLM (𝕜 := ℝ) reCLM (c • φ) =
      c.re • postcompCLM (𝕜 := ℝ) reCLM φ - c.im • postcompCLM (𝕜 := ℝ) imCLM φ := by
  ext x
  simp

theorem postcompCLM_imCLM_smul (c : ℂ) (φ : 𝓓^{n}(Ω, ℂ)) :
    postcompCLM (𝕜 := ℝ) imCLM (c • φ) =
      c.re • postcompCLM (𝕜 := ℝ) imCLM φ + c.im • postcompCLM (𝕜 := ℝ) reCLM φ := by
  ext x
  simp

@[simp]
theorem postcompCLM_reCLM_ofRealCLM (φ : 𝓓^{n}(Ω, ℝ)) :
    postcompCLM (𝕜 := ℝ) reCLM (postcompCLM (𝕜 := ℝ) ofRealCLM φ) = φ := by
  ext x
  simp

@[simp]
theorem postcompCLM_imCLM_ofRealCLM (φ : 𝓓^{n}(Ω, ℝ)) :
    postcompCLM (𝕜 := ℝ) imCLM (postcompCLM (𝕜 := ℝ) ofRealCLM φ) = 0 := by
  ext x
  simp

/-- A complex test function is the sum `Re φ + i Im φ` of its real and imaginary parts. -/
theorem postcompCLM_re_add_I_smul_im (φ : 𝓓^{n}(Ω, ℂ)) :
    postcompCLM (𝕜 := ℝ) ofRealCLM (postcompCLM (𝕜 := ℝ) reCLM φ) +
      I • postcompCLM (𝕜 := ℝ) ofRealCLM (postcompCLM (𝕜 := ℝ) imCLM φ) = φ := by
  ext x
  simp [mul_comm I]

end Complex

end TestFunction
