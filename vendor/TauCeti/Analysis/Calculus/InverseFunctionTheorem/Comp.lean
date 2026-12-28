/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/InverseFunctionTheorem/Comp.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Regularity read through a local diffeomorphism

Let `φ` be a `Cᵐ` map, `m ≠ 0`, whose derivative at `a` is invertible. If `f ∘ φ` is `Cⁿ` at `a`
for some `n ≤ m`, then `f` is `Cⁿ` at `φ a` (`ContDiffAt.of_comp_right`): near `φ a`, `f` is
`f ∘ φ` composed with the local inverse of `φ`, which is `Cᵐ` by the inverse function theorem
(`ContDiffAt.to_localInverse`). This is how smoothness of a map defined on a surface is read off in
a chart that covers its domain only up to a periodicity, such as the cylindrical chart of an end.
Together with the chain rule, `f ∘ φ` is then `Cⁿ` at `a` exactly when `f` is `Cⁿ` at `φ a`
(`ContDiffAt.contDiffAt_comp_iff`).

The same holds for differentiability at a point, over any nontrivially normed field and for a
complete domain `E`: if `φ` has a strict derivative at `a` that is a continuous linear equivalence,
then `f ∘ φ` is differentiable at `a` exactly when `f` is differentiable at `φ a`
(`HasStrictFDerivAt.differentiableAt_comp_iff`).
-/

public section

namespace ContDiffAt

variable {𝕂 : Type*} [RCLike 𝕂]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕂 G]

end ContDiffAt

namespace HasStrictFDerivAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Differentiability read through a local diffeomorphism.** If `φ` has a strict derivative at `a`
that is a continuous linear equivalence, then `f ∘ φ` is differentiable at `a` exactly when `f` is
differentiable at `φ a`. -/
theorem differentiableAt_comp_iff {f : F → G} {φ : E → F} {L : E ≃L[𝕜] F} {a : E}
    (hφ : HasStrictFDerivAt φ (L : E →L[𝕜] F) a) :
    DifferentiableAt 𝕜 (f ∘ φ) a ↔ DifferentiableAt 𝕜 f (φ a) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comp a hφ.differentiableAt⟩
  -- Near `φ a`, `f` is `f ∘ φ` composed with the local inverse of `φ`.
  rw [← hφ.localInverse_apply_image] at hf
  refine (hf.comp _ hφ.to_localInverse.differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [hφ.eventually_right_inverse] with w hw
  exact congrArg f hw.symm

end HasStrictFDerivAt
