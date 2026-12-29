/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/ContDiffMapSupportedIn.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Basic facts about functions supported in a compact set

Elementary properties of the space `𝓓^{n}_{K}(E, F)` of `C^n` functions `E → F` supported in a
compact set `K`.

## Main results

* `ContDiffMapSupportedIn.differentiable`: for `1 ≤ n`, the elements of `𝓓^{n}_{K}(E, F)` are
  differentiable.
* `ContDiffMapSupportedIn.eq_zero_of_not_finiteDimensional`: when `E` is infinite-dimensional,
  `𝓓^{n}_{K}(E, F)` is zero.
* `ContDiffMapSupportedIn.exists_eqOn_one_of_subset_interior`: any compact subset of the
  interior of `K` admits a cutoff supported in `K` and equal to one on that subset.
* `ContDiffMapSupportedIn.structureMapCLM_apply_eq_zero_of_notMem`: the structure maps, that is
  the derivatives of `f ∈ 𝓓^{n}_{K}(E, F)`, vanish off `K`.
* `ContDiffMapSupportedIn.isVonNBounded_iff`: bounded sets of `𝓓^{n}_{K}(E, F)` are those with
  uniformly bounded derivatives of each order at most `n`.
* `ContDiffMapSupportedIn.supSeminorm_eq_of_scalars`: the `C^k` seminorms over two nontrivially
  normed fields acting on `F` compatibly with its real structure coincide.
* `ContDiffMapSupportedIn.supSeminorm_postcompCLM_le`: postcomposition with `T` increases the
  `C^k` seminorms at most by the factor `‖T‖`.
* `ContDiffMapSupportedIn.supSeminorm_postcompCLM_le_of_norm_le_one`: in particular a map of norm
  at most one, such as the real or imaginary part `ℂ →L[ℝ] ℝ`, does not increase them.
-/

public section

open Bornology TopologicalSpace
open scoped Distributions

namespace ContDiffMapSupportedIn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ∞} {K : Compacts E}

/-- A compact set `K` in the interior of a compact set `K'` has a `C^n` cutoff supported in `K'`
and equal to one on `K`. In infinite dimension `K'` has empty interior (Riesz), so `K` is empty. -/
theorem exists_eqOn_one_of_subset_interior [One F] {K' : Compacts E}
    (h : (K : Set E) ⊆ interior K') : ∃ χ : 𝓓^{n}_{K'}(E, F), Set.EqOn χ 1 K := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · exact ⟨0, fun x hx ↦ absurd (FiniteDimensional.of_totallyBounded_nhds ℝ
      (mem_interior_iff_mem_nhds.1 (h hx)) K'.isCompact.totallyBounded) hE⟩
  obtain ⟨ψ, hψ, -, hψ1, -, hψK'⟩ := K.isCompact.exists_contDiff_cutoff isOpen_interior h
  have hs : Function.support (fun y ↦ ψ y • (1 : F)) ⊆ K' :=
    (Function.support_smul_subset_left _ _).trans <|
      (subset_tsupport _).trans (hψK'.trans interior_subset)
  refine ⟨.of_support_subset ((hψ.of_le (by simp)).smul contDiff_const) hs, fun x hx ↦ ?_⟩
  have hx1 : ψ x = 1 := interior_subset (hψ1 hx)
  simp [coe_of_support_subset, hx1]

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

section Postcomp

variable {𝕜} {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [SMulCommClass ℝ 𝕜 F']

end Postcomp

end ContDiffMapSupportedIn
