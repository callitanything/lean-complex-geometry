/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/Dual/Norming.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.Semicontinuity.Lindelof
import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Norming subsets of the continuous dual

On a separable subset of a seminormed space, any prescribed family of continuous linear
functionals recovering the norm has a countable subfamily with the same property.
The family need not be norm separable, and the space need not be complete.
The extraction uses Mathlib's `exists_countable_lowerSemicontinuous_isLUB`.
This is useful for reducing scalar measurability tests to countably many functions.
Applied to the differences of points of a separable set in a real or complex normed space, it
gives a sequence of functionals of norm at most one separating the points of that set
(`TopologicalSpace.IsSeparable.exists_seq_dual_injOn`).

A finite-dimensional subspace of a real or complex normed space has a finite norming set of
functionals in the dual unit ball, with any prescribed loss `A > 1`
(`Submodule.exists_finset_strongDual_norming`). This is the dual form of the operator statement
`Submodule.exists_finset_norming`, applied in the bidual.

A norming subspace of the dual also admits, for each `t < 1`, a choice of norm-one-bounded
functionals almost attaining the norm at every point (`TauCeti.exists_norming_selection`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*,
  Volume I, §1.1, especially Corollary 1.1.10.
-/

public section

open Set TopologicalSpace

section Extraction

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

end Extraction

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

end RCLike

section Finite

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

end Finite

section Selection

namespace TauCeti

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : Submodule 𝕜 (StrongDual 𝕜 X)}

/-- A norming subspace `Y` admits, for each `t < 1`, a choice of functionals `ψ c ∈ Y` of norm
at most one with `t ‖c‖ ≤ ‖ψ c c‖`, and `ψ 0 = 0`. -/
theorem exists_norming_selection
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖) {t : ℝ} (ht : t < 1) :
    ∃ ψ : X → StrongDual 𝕜 X, ψ 0 = 0 ∧ ∀ c, ψ c ∈ Y ∧ ‖ψ c‖ ≤ 1 ∧ t * ‖c‖ ≤ ‖ψ c c‖ := by
  classical
  -- Where `‖c‖ = 0` the zero functional works; elsewhere `t ‖c‖ < ‖c‖`.
  have H (c : X) (hc : ‖c‖ ≠ 0) : ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ t * ‖c‖ ≤ ‖y c‖ := by
    obtain ⟨y, hy, hy1, hlt⟩ :=
      hY c (t * ‖c‖) (by nlinarith [(norm_nonneg c).lt_of_ne' hc])
    exact ⟨y, hy, hy1, hlt.le⟩
  choose ψ hψY hψ1 hψ using H
  refine ⟨fun c ↦ if hc : ‖c‖ = 0 then 0 else ψ c hc, by simp, fun c ↦ ?_⟩
  by_cases hc : ‖c‖ = 0
  · simp [hc]
  · simpa [hc] using ⟨hψY c hc, hψ1 c hc, hψ c hc⟩

end TauCeti

end Selection
