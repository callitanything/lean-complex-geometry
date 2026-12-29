/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Lp/SmoothApprox.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.Geometry.Manifold.SmoothApprox.Lp

/-!
# Smooth approximation in `Lᵖ` with control of the support

Mathlib's `MeasureTheory.MemLp.exist_eLpNorm_sub_le` approximates a function in `Lᵖ`, `p < ∞`, by
smooth compactly supported functions, with no control on where the approximants live. If the
function vanishes off a closed set `s`, the approximants can be taken to be supported in any
neighbourhood `t` of `s`, for example a closed thickening `Metric.cthickening δ s` with `δ > 0`.
This is the case of the model space `𝓘(ℝ, E)` of the manifold statement
`MeasureTheory.MemLp.exists_contMDiff_tsupport_subset_eLpNorm_sub_le`.

Such support control is what is needed to pass a statement about an operator off the support of
its argument from smooth functions to all of `Lᵖ`.

The approximants can moreover be taken to be smooth *tensors*: finite sums
`x ↦ ∑ j, ψ j x • v j` of smooth compactly supported real functions `ψ j` times vectors `v j` of
the target space. A bounded operator on scalar functions acts on such sums through its action on
each `ψ j`, so these sums are the natural core on which a scalar operator is compared with its
extension to Banach-valued functions. Since all the approximants of a function cut off to a ball
can be supported in one larger ball, where the `Lᵇ` norm controls every smaller `Lᵃ` norm by
Hölder's inequality, a single sequence of smooth tensors approximates a function in `Lᵃ ∩ Lᵇ` in
both norms at once.

## Main results

* `MeasureTheory.MemLp.exist_contDiff_tsupport_subset_eLpNorm_sub_le`: smooth approximation in
  `Lᵖ` with support in a prescribed neighbourhood.
* `MeasureTheory.MemLp.exists_sum_smul_tsupport_subset_eLpNorm_sub_lt`: the same with smooth
  tensors.
* `MeasureTheory.MemLp.exists_sum_smul_tsupport_subset_eLpNorm_sub_lt_of_le`: for a neighbourhood
  of finite measure and any given `a ≤ b`, the approximants can also be taken small in `Lᵃ`.
* `MeasureTheory.MemLp.exists_sum_smul_eLpNorm_sub_lt_of_memLp` and its sequential form
  `MeasureTheory.MemLp.exists_seq_sum_smul_tendsto_eLpNorm_sub_of_memLp`: simultaneous
  approximation in `Lᵃ` and `Lᵇ`, `a ≤ b`, `1 ≤ b < ∞`, by smooth tensors.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold Topology

namespace MeasureTheory.MemLp

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

/-- A function in `Lᵖ`, `1 ≤ p < ∞`, vanishing almost everywhere off a closed set `s` is the
`Lᵖ` limit of smooth compactly supported functions supported in `t`, for any neighbourhood `t`
of `s`. -/
theorem exist_contDiff_tsupport_subset_eLpNorm_sub_le {p : ENNReal} (hp : p ≠ ⊤) (hp₁ : 1 ≤ p)
    {f : E → F} (hf : MemLp f p μ) {s t : Set E} (hs : IsClosed s) (ht : t ∈ 𝓝ˢ s)
    (hfs : ∀ᵐ y ∂μ, y ∉ s → f y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ tsupport g ⊆ t ∧
      eLpNorm (f - g) p μ ≤ ENNReal.ofReal ε := by
  obtain ⟨g, hgc, hgt, hfg⟩ := hf.exists_contMDiff_tsupport_subset_eLpNorm_sub_le 𝓘(ℝ, E) hp hp₁
    hs ht hfs (ENNReal.ofReal_pos.2 hε).ne'
  exact ⟨g, hgc, contMDiff_iff_contDiff.1 g.contMDiff, hgt, hfg⟩

end MeasureTheory.MemLp

namespace MeasureTheory

end MeasureTheory

namespace MeasureTheory.Lp

end MeasureTheory.Lp
