/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/Pompeiu/Holder/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import TauCeti.Analysis.Complex.CauchyKernel
public import TauCeti.Analysis.Convolution.Holder
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Hölder bounds for the planar Cauchy transform

The input support and output disc are fixed separately. Truncating the reciprocal kernel at the
sum of their radii preserves the actual Cauchy integral and yields bounds in the Hölder norm.
The normalization is `π⁻¹`, with conjugate Wirtinger operator
`(2 : ℂ)⁻¹ • (D f 1 + I • D f I)`, where `D f` is the real Fréchet derivative.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, Appendix B.
* The Cauchy/Beurling Hölder development in `t4v1/damian_formalizare`,
  `MorseFloer/Part2/CauchyPompeiu.lean` and `CauchyHolder.lean`, uses a Cauchy transform with
  normalization `(2π)⁻¹` for twice the conjugate Wirtinger derivative. The normalization here
  is twice that transform.
-/

public noncomputable section

open MeasureTheory Metric Set Complex
open scoped NNReal

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F} {c w : ℂ} {r R : ℝ}

/-- The normalized Cauchy transform has a fixed-disc supremum bound `2(r+R) M` whenever the
source is supported in the input disc and bounded by `M`. -/
theorem norm_pi_inv_smul_integral_sub_inv_smul_le
    (hr : 0 ≤ r) (hR : 0 ≤ R) (hs : Function.support f ⊆ closedBall c r)
    {M : ℝ} (hM : ∀ z, ‖f z‖ ≤ M) (hw : w ∈ closedBall c R) :
    ‖(Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • f z‖ ≤ 2 * (r + R) * M := by
  rw [integral_sub_inv_smul_eq_truncatedCauchyKernel_smul hs hw, norm_smul]
  have hb := norm_integral_kernel_smul_sub_le
    (integrable_truncatedCauchyKernel (r + R)) (ae_of_all _ fun z ↦ hM (w - z))
  rw [integral_norm_truncatedCauchyKernel (add_nonneg hr hR)] at hb
  calc
    _ ≤ ‖(Real.pi : ℂ)⁻¹‖ * ((2 * Real.pi * (r + R)) * M) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = _ := by
      simp only [norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      field_simp

end TauCeti
