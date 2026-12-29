/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Operator/Dense.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Extending bounded-operator convergence from dense subsets

This file records standard density arguments for uniformly bounded families of continuous
semilinear maps between seminormed spaces. Pointwise convergence on a dense subset extends to
pointwise convergence everywhere (`ContinuousLinearMap.tendsto_apply_of_dense`) and hence transfers
pointwise continuity from a dense subset or dense span
(`ContinuousLinearMap.continuous_apply_of_dense`,
`ContinuousLinearMap.continuous_apply_of_dense_span`). Uniform Cauchy convergence on a parameter
set likewise extends from a dense subset (`ContinuousLinearMap.uniformCauchySeqOn_apply_of_dense`),
so an eventually bounded family into a complete normed space that converges on a dense subset or
dense span converges strongly everywhere to a continuous semilinear map
(`ContinuousLinearMap.exists_tendsto_apply_of_dense`,
`ContinuousLinearMap.exists_tendsto_apply_of_dense_span`). These rest on the estimate
`ContinuousLinearMap.norm_sub_apply_le_of_norm_le`, which moves the point at which a difference of
two bounded operators is evaluated to a nearby point of the dense subset.

For series, the same kind of estimate shows that if the finite partial sums `∑ i ∈ s, T i` of a
family of operators into a complete space are uniformly bounded, then the vectors `x` for which
`∑ i, T i x` converges form a closed set (`ContinuousLinearMap.isClosed_setOf_summable_apply`).
-/

public section

namespace ContinuousLinearMap

open Filter
open scoped Topology Uniformity

variable {𝕜 𝕜₂ X Y : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
variable {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂]
variable [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [SeminormedAddCommGroup Y] [NormedSpace 𝕜₂ Y]

/-- If the finite partial sums of a family of operators into a complete space are uniformly
bounded, then the vectors `x` for which the series `∑ i, T i x` converges form a closed set. -/
theorem isClosed_setOf_summable_apply [CompleteSpace Y] {ι : Type*} {T : ι → X →SL[σ₁₂] Y}
    {A : ℝ} (hT : ∀ s : Finset ι, ‖∑ i ∈ s, T i‖ ≤ A) : IsClosed {x | Summable fun i ↦ T i x} := by
  refine isClosed_of_closure_subset fun x hx ↦ summable_iff_vanishing_norm.mpr fun ε hε ↦ ?_
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / (2 * (|A| + 1))) (by positivity)
  rw [lt_div_iff₀ (by positivity), dist_eq_norm] at hxy
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hy (ε / 2) (half_pos hε)
  refine ⟨s, fun t ht ↦ ?_⟩
  have h : ‖∑ i ∈ t, T i x‖ ≤ ‖(∑ i ∈ t, T i) (x - y)‖ + ‖∑ i ∈ t, T i y‖ := by
    simpa only [sum_apply, map_sub] using norm_le_norm_sub_add (∑ i ∈ t, T i x) (∑ i ∈ t, T i y)
  have hop : ‖∑ i ∈ t, T i‖ * ‖x - y‖ ≤ (|A| + 1) * ‖x - y‖ := by
    gcongr
    linarith [hT t, le_abs_self A]
  linarith [hs t ht, le_opNorm (∑ i ∈ t, T i) (x - y)]

end ContinuousLinearMap
