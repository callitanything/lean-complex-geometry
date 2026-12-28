/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/LocallyConvex/Bounded.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Von Neumann boundedness helpers

A product `s ×ˢ t` of von Neumann bounded subsets of two topological spaces with a `𝕜`-action is
von Neumann bounded in the product space (`Bornology.IsVonNBounded.prod`, used to check the
boundedness condition in Mathlib's `Bundle.RiemannianMetric` for the product of two Riemannian
metrics).

The translate `(p + ·) ⁻¹' s` of a von Neumann bounded set is von Neumann bounded
(`Bornology.IsVonNBounded.preimage_add`). This is used to transport Mathlib's gauge, which is
centred at `0`, to an arbitrary centre.

Moreover, scaling a von Neumann bounded set by a constant keeps it von Neumann bounded
(`Bornology.IsVonNBounded.smul_set`), the norms of a continuous semilinear map into a seminormed
space are bounded above on any von Neumann bounded set
(`Bornology.IsVonNBounded.bddAbove_range_norm_apply`), and so is every
continuous seminorm (`Bornology.IsVonNBounded.bddAbove_image_seminorm`). Finally, an `R`-linear
map from a finitely generated `R`-module into a seminormed `K`-vector space has von Neumann bounded
range over `K` whenever `‖algebraMap R K r‖ ≤ 1` for all `r : R`
(`LinearMap.isVonNBounded_range_of_finite`).
-/

public section

open Set
open scoped Pointwise

namespace Bornology

section Prod

variable {𝕜 E F : Type*} [SeminormedRing 𝕜]
  [Zero E] [SMul 𝕜 E] [TopologicalSpace E] [Zero F] [SMul 𝕜 F] [TopologicalSpace F]

end Prod

/-- The translate of a von Neumann bounded set is von Neumann bounded. -/
protected theorem IsVonNBounded.preimage_add {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E] {s : Set E}
    (hb : IsVonNBounded 𝕜 s) (p : E) : IsVonNBounded 𝕜 ((p + ·) ⁻¹' s) := by
  simpa [← image_vadd, image_add_left] using hb.vadd (-p)

section Normed

variable {𝕜₁ 𝕜₂ E F : Type*} [NormedDivisionRing 𝕜₁] [NontriviallyNormedField 𝕜₂]
  {σ : 𝕜₁ →+* 𝕜₂} [RingHomSurjective σ] [RingHomIsometric σ]
  [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]

end Normed

end Bornology
