/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/Harmonic/Ball.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Normed.Module.Ball
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# Ball normalizations for harmonic functions

Translations and dilations reduce local arguments about harmonic functions on a ball
`Metric.ball x r` to arguments on the unit ball. The files
`TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry` and
`TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation` prove the underlying invariance of
harmonicity under translations and nonzero dilations. This file packages the corresponding
consumer forms for metric balls, using the generic set normalizations from
`TauCeti.Analysis.Normed.Module.Ball`.

The main statement is `harmonicOnNhd_comp_const_add_smul_ball_iff`: for `0 < r`, the
normalized function `y ↦ f (x + r • y)` is harmonic near the unit ball if and only if `f` is
harmonic near `Metric.ball x r`.

## Main declarations

* `TauCeti.harmonicOnNhd_comp_add_right_ball_zero_iff`,
  `TauCeti.harmonicOnNhd_comp_add_right_closedBall_zero_iff`: translation-normalized
  harmonicity on a ball and on a closed ball.
* `TauCeti.harmonicOnNhd_comp_const_add_smul_ball_radius_iff`: ball-level affine normalization
  by `y ↦ x + c • y` for nonzero scale `c`.
* `TauCeti.harmonicOnNhd_comp_const_add_smul_ball_iff`: the unit-ball specialization.
* `TauCeti.harmonicOnNhd_comp_inv_smul_sub_ball_iff`: harmonicity on `Metric.ball c (ρ * s)`
  transported to `Metric.ball 0 s` in another space, along the homothety `w ↦ ρ⁻¹ • (w - c)`
  followed by a linear isometry equivalence.
-/

public section

namespace TauCeti

open InnerProductSpace

variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Translation-normalized harmonicity on a closed ball. The function `y ↦ f (y + x)` is
harmonic near the radius-`r` closed ball centered at `0` exactly when `f` is harmonic near the
corresponding closed ball centered at `x`. -/
theorem harmonicOnNhd_comp_add_right_closedBall_zero_iff (x : E) (r : ℝ) {f : E → F} :
    HarmonicOnNhd (fun y ↦ f (y + x)) (Metric.closedBall 0 r) ↔
      HarmonicOnNhd f (Metric.closedBall x r) := by
  have hpre : Metric.closedBall (0 : E) r = (fun y ↦ y + x) ⁻¹' Metric.closedBall x r := by
    ext y
    simp [Metric.mem_closedBall, dist_eq_norm]
  rw [hpre]
  exact harmonicOnNhd_comp_add_right_iff x

end TauCeti
