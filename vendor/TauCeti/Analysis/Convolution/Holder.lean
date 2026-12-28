/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Convolution/Holder.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Group.EvenFunction
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Topology.MetricSpace.HolderNorm

/-!
# Integrable kernels preserve bounded Hölder estimates

Convolution with an integrable scalar kernel preserves both an almost-everywhere bound and a Hölder
constant, multiplying each by the integral of the kernel norm. This applies to truncated planar
Cauchy and Newtonian kernels, and to the normalized smoothing kernels used to pass their
estimates from smooth to Hölder data. An even kernel with vanishing integral sees only the second
differences `f (x + h) + f (x - h) - 2 f x` of the function it is convolved with, so a bound
`H ‖h‖ ^ s` on them bounds the convolution by `H` times the `s`-th moment of the kernel; this is
how the Littlewood–Paley blocks of a function in the Zygmund class are estimated.
-/

public noncomputable section

open MeasureTheory Metric Set
open scoped NNReal

namespace TauCeti

section

variable {E 𝕜 F : Type*} [Sub E] [MeasurableSpace E] {μ : Measure E}
  [NormedAddCommGroup 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [SMulZeroClass 𝕜 F] [IsBoundedSMul 𝕜 F]
  {K : E → 𝕜} {f : E → F} {M : ℝ}

/-- An integrable scalar kernel multiplies an almost-everywhere bound on the translated function by
its `L¹` norm. -/
theorem norm_integral_kernel_smul_sub_le (hK : Integrable K μ) {w : E}
    (hM : ∀ᵐ z ∂μ, ‖f (w - z)‖ ≤ M) :
    ‖∫ z, K z • f (w - z) ∂μ‖ ≤ (∫ z, ‖K z‖ ∂μ) * M := by
  calc
    _ ≤ ∫ z : E, ‖K z‖ * M ∂μ := norm_integral_le_of_norm_le (hK.norm.mul_const M)
      (hM.mono fun z hz ↦ (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
    _ = _ := integral_mul_const _ _

end

variable {E 𝕜 F : Type*} [NormedAddCommGroup E] [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]
  {K : E → 𝕜} {f : E → F} {M : ℝ}

omit [NormedSpace ℝ F] in
/-- A kernel cutoff at the sum of the support and output radii leaves its convolution
integrand unchanged on the output disc. -/
theorem indicator_kernel_smul_sub_eq {c w : E} {r R : ℝ}
    (hs : Function.support f ⊆ closedBall c r) (hw : w ∈ closedBall c R) (z : E) :
    (closedBall 0 (r + R)).indicator K z • f (w - z) = K z • f (w - z) := by
  by_cases hz : z ∈ closedBall 0 (r + R)
  · rw [indicator_of_mem hz]
  · have hf : f (w - z) = 0 := by
      apply Function.notMem_support.mp
      intro hf
      have hz' : ‖z‖ ≤ r + R := by
        calc
          ‖z‖ = dist w (w - z) := by simp
          _ ≤ dist w c + dist c (w - z) := dist_triangle _ _ _
          _ ≤ R + r := add_le_add (mem_closedBall.mp hw)
            (by simpa only [dist_comm] using mem_closedBall.mp (hs hf))
          _ = r + R := by ring
      exact hz (mem_closedBall_zero_iff.mpr hz')
    simp only [hf, smul_zero]

variable [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopologyEither E F] {μ : Measure E}

end TauCeti
