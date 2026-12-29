/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/TemperedDistribution/SmulLeft.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Distribution.TemperedDistribution
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# Multiplication of tempered distributions by functions of temperate growth

Mathlib's `TemperedDistribution.smulLeftCLM F g` multiplies a tempered distribution by a function
`g` of temperate growth, through its action `u ↦ g • u` on test functions. This file records that
on the tempered distribution of a Schwartz function `f`, taken against any measure of temperate
growth, it is the tempered distribution of the pointwise product `g • f`, so that it extends
Mathlib's `SchwartzMap.smulLeftCLM`. Mathlib proves the corresponding statement for `g` of
temperate growth lying in `Lᵖ`, acting on `L^q` functions with Hölder exponents
(`MeasureTheory.Lp.toTemperedDistribution_smul_eq`).

Directional derivatives of such products obey the Leibniz rule
`∂_v (g f) = (∂_v g) f + g ∂_v f`, where `∂_v g` is the classical derivative `x ↦ Dg(x) v`, again
a function of temperate growth. By duality this is the Leibniz rule for Schwartz functions
(`SchwartzMap.lineDerivOp_smulLeftCLM`).

## Main results

* `TemperedDistribution.smulLeftCLM_eq_zero_of_not_hasTemperateGrowth`: for a symbol without
  temperate growth, `smulLeftCLM` is the junk value `0`.
* `TemperedDistribution.dsupport_sub_smulLeftCLM_subset`: multiplication by a function equal to
  `1` on an open set does not change a tempered distribution there.
* `TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq`: multiplication by `g` on
  tempered distributions extends multiplication by `g` on Schwartz functions.
* `TemperedDistribution.lineDerivOp_smulLeftCLM`: the Leibniz rule for the product of a tempered
  distribution with a function of temperate growth.
* `TemperedDistribution.lineDerivOp_smulLeftCLM_schwartzMap`: the Leibniz rule for a Schwartz
  multiplier, with its derivative written as the Schwartz function `∂_v φ`.
* `TemperedDistribution.smulLeftCLM_delta`: multiplication of the Dirac mass by a function of
  temperate growth, `g • δ_ξ = g(ξ) δ_ξ`.
* `TemperedDistribution.delta_ne_zero`: the Dirac mass `δ_ξ` is nonzero.
-/

public section

namespace TemperedDistribution

open MeasureTheory
open scoped SchwartzMap LineDeriv

section TVS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℂ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]

/-- Multiplication by a function without temperate growth is the junk value `0`, because
`SchwartzMap.smulLeftCLM` is `0` for such a function. -/
@[simp]
theorem smulLeftCLM_eq_zero_of_not_hasTemperateGrowth {g : E → ℂ}
    (hg : ¬ g.HasTemperateGrowth) : smulLeftCLM F g = 0 := by
  refine ContinuousLinearMap.ext fun u => ?_
  ext f'
  simp [hg]

end TVS

section Deriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- **The Leibniz rule for tempered distributions**: for `g` of temperate growth,
`∂_v (g f) = (∂_v g) f + g ∂_v f`, where `∂_v g` is the classical derivative `x ↦ Dg(x) v`. -/
theorem lineDerivOp_smulLeftCLM {g : E → ℂ} (hg : g.HasTemperateGrowth) (f : 𝓢'(E, F)) (v : E) :
    ∂_{v} (smulLeftCLM F g f) =
      smulLeftCLM F (fun x ↦ fderiv ℝ g x v) f + smulLeftCLM F g (∂_{v} f) := by
  ext u
  simp [SchwartzMap.lineDerivOp_smulLeftCLM _ hg, ← map_add]

end Deriv

section Delta

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Delta

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Multiplication by a function on tempered distributions extends the pointwise multiplication of
Schwartz functions, for the embedding of Schwartz functions against any measure of temperate
growth. (If `g` is not of temperate growth, both multiplications are zero.) -/
theorem smulLeftCLM_toTemperedDistributionCLM_eq {μ : Measure E} [μ.HasTemperateGrowth]
    {g : E → ℂ} (f : 𝓢(E, F)) :
    smulLeftCLM F g (SchwartzMap.toTemperedDistributionCLM E F μ f) =
      SchwartzMap.toTemperedDistributionCLM E F μ (SchwartzMap.smulLeftCLM F g f) := by
  ext u
  by_cases hg : g.HasTemperateGrowth
  · simp only [smulLeftCLM_apply_apply, SchwartzMap.toTemperedDistributionCLM_apply_apply,
      SchwartzMap.smulLeftCLM_apply_apply hg, smul_smul, smul_eq_mul, mul_comm]
  · simp [hg]

end TemperedDistribution
