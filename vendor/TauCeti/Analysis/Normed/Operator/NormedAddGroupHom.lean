/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Operator/NormedAddGroupHom.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Group.Hom
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Comparing linear and additive operator norms

A continuous semilinear map and a bounded additive homomorphism with the same values have the
same operator norm (`ContinuousLinearMap.norm_eq_normedAddGroupHom`). When the scalar ring
homomorphism is isometric, `ContinuousLinearMap.toNormedAddGroupHom` forgets scalar linearity to
produce a `NormedAddGroupHom` with the same underlying function, operator norm, kernel, additive
group operations, identity, and composition. This lets quotient, completion, and norm-lifting
results for bounded additive homomorphisms apply directly to continuous linear operators.
-/

public section

open scoped NNReal

namespace ContinuousLinearMap

section NormEq

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜₂ F] {σ : 𝕜 →+* 𝕜₂}

/-- A continuous semilinear map and a bounded additive homomorphism with the same values have
the same operator norm. -/
theorem norm_eq_normedAddGroupHom (f : E →SL[σ] F) (g : NormedAddGroupHom E F)
    (h : ∀ x, f x = g x) : ‖f‖ = ‖g‖ := by
  rw [norm_def, NormedAddGroupHom.norm_def]
  simp only [h]

end NormEq

section ToNormedAddGroupHom

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜₂ F] {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]

end ToNormedAddGroupHom

end ContinuousLinearMap
