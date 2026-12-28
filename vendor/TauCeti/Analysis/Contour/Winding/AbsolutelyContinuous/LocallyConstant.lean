/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Contour/Winding/AbsolutelyContinuous/LocallyConstant.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Analysis.Contour.Winding.LocallyConstant

/-!
# Local constancy of winding numbers for absolutely continuous curves

The winding number of a closed absolutely continuous curve is locally constant off its trace,
and is consequently constant on each connected component of the trace complement. In particular,
around an off-curve point where the winding number of an absolutely continuous curve vanishes, it
vanishes on a whole ball that stays off the curve
(`AbsolutelyContinuousOnInterval.exists_ball_windingNumber_zero`): this is the local matching data
that Dixon's argument for the homology form of Cauchy's theorem uses.
-/

public section

open Complex MeasureTheory Set

namespace TauCeti.Contour

/-- The winding number of a closed absolutely continuous curve is locally constant off its trace. -/
theorem _root_.AbsolutelyContinuousOnInterval.isLocallyConstant_windingNumber
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) :
    IsLocallyConstant (fun z : {z : ℂ // z ∉ γ '' uIcc a b} ↦ windingNumber γ a b z.val) := by
  exact hγ.continuousOn.isLocallyConstant_windingNumber_of_integer
    hγ.intervalIntegrable_deriv_of_finiteDimensional
    (fun _ hz ↦ hγ.exists_int_windingNumber hclosed hz)

end TauCeti.Contour
