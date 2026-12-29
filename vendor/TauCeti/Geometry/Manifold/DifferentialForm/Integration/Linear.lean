/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DifferentialForm/Integration/Linear.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.OrientationLift

/-!
# Linearity of actual signed chart integrals

Signed chart coefficients commute with finite sums and constant scalar multiplication.
The actual orientation-lift chart integral is additive when its coefficients are integrable,
and homogeneous even for the total integral of an arbitrary rough form. All integrability
hypotheses refer to the actual signed coefficients in an explicitly supplied model basis.
-/

public section

noncomputable section

open MeasureTheory
open scoped Manifold

namespace TauCeti.RoughForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

/-- The zero form has zero signed coefficient, including outside the chart target. -/
@[simp]
theorem signedInChartAt_zero (b : Module.Basis (Fin k) ℝ E) (α : M)
    (σ : {x : M // x ∈ (extChartAt I α).source} → ℤˣ) (y : E) :
    (0 : RoughForm I M ℝ k).signedInChartAt b α σ y = 0 := by
  classical
  simp [signedInChartAt_apply]

/-- Constant scalar multiplication commutes with the actual signed chart coefficient. -/
theorem signedInChartAt_smul (c : ℝ) (φ : RoughForm I M ℝ k)
    (b : Module.Basis (Fin k) ℝ E) (α : M)
    (σ : {x : M // x ∈ (extChartAt I α).source} → ℤˣ) (y : E) :
    (c • φ).signedInChartAt b α σ y = c * φ.signedInChartAt b α σ y := by
  have heq : c • φ = (fun x ↦ c • φ x) := funext fun _ ↦ rfl
  rw [heq]
  exact signedInChartAt_fun_smul (fun _ ↦ c) φ b α σ y

variable [MeasurableSpace E]

end TauCeti.RoughForm

namespace TauCeti.Manifold.OrientationLift

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {k : ℕ}

end TauCeti.Manifold.OrientationLift
