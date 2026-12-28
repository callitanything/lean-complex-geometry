/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/Annulus/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Topology of the annulus

For `0 ≤ r₁ < r₂`, this file describes the open annulus `ball z₀ r₂ \ closedBall z₀ r₁` and the
closed annulus `closedBall z₀ r₂ \ ball z₀ r₁` in `ℂ`. For the centre `z₀ = 0` they are described
through the norm and through polar coordinates `(r, θ) ↦ r e^{iθ}`; the closure and the frontier
are computed for an arbitrary centre.

## Main results

* `TauCeti.Complex.isPreconnected_ball_diff_closedBall`: the open annulus centred at the origin is
  connected.
* `TauCeti.Complex.closure_ball_diff_closedBall`: the closure of the open annulus is the closed
  annulus.
* `TauCeti.Complex.sphere_subset_closure_ball_diff_closedBall`: that closure contains every circle
  with radius in `[r₁, r₂]`.

The frontier of the open annulus lies on the two boundary circles, by the metric-space lemma
`TauCeti.frontier_ball_inter_compl_closedBall_subset`.
-/

public section

open Complex Set Metric

namespace TauCeti.Complex

/-- The open annulus `ball 0 r₂ \ closedBall 0 r₁` is the set of points with norm in
`Ioo r₁ r₂`. -/
theorem ball_diff_closedBall_eq_preimage (r₁ r₂ : ℝ) :
    ball (0 : ℂ) r₂ \ closedBall 0 r₁ = norm ⁻¹' Ioo r₁ r₂ := by
  ext z
  simp only [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, mem_preimage,
    mem_Ioo]
  exact and_comm

/-- Polar coordinates `(r, θ) ↦ r e^{iθ}` map `S × ℝ` onto the set of points with norm in `S`,
for any set `S` of nonnegative radii. -/
theorem image_polar_prod_univ {S : Set ℝ} (hS : S ⊆ Ici 0) :
    (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) '' (S ×ˢ univ) = norm ⁻¹' S := by
  ext z
  constructor
  · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
    rw [mem_preimage, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hS hr)]
    exact hr
  · intro hz
    exact ⟨(‖z‖, arg z), ⟨hz, mem_univ _⟩, norm_mul_exp_arg_mul_I z⟩

/-- The open annulus is connected. -/
theorem isPreconnected_ball_diff_closedBall {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (r₂ : ℝ) :
    IsPreconnected (ball (0 : ℂ) r₂ \ closedBall 0 r₁) := by
  rw [ball_diff_closedBall_eq_preimage,
    ← image_polar_prod_univ (S := Ioo r₁ r₂) fun r hr => hr₁.trans hr.1.le]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

end TauCeti.Complex
