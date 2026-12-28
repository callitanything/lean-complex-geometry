/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Morse/Bott/Chart/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Morse–Bott charts

Near a point `x` of a Morse–Bott critical submanifold of a function `f`, there is a chart of the
maximal atlas, centred at `x`, in which `f` is its critical value plus a diagonal quadratic form
that ignores the directions along the submanifold: after a linear change of coordinates
`L : E ≃ (Fin n → ℝ)`,

`f y = f x + (1/2) Σᵢ wᵢ (L (ψ y))ᵢ²`, with every `wᵢ ∈ {-1, 0, 1}`.

Such a chart is recorded as a `TauCeti.MorseBottChart`. The coordinates of weight `0` are the
coordinates along the critical submanifold and those of weight `±1` its negative and positive
normal coordinates. The Morse charts `TauCeti.MorseChart`, in which every weight is `±1`, extend
this structure, so the chart calculus of this file applies to them as well.

In a Morse–Bott chart the critical points of `f` are exactly the points whose coordinates of
nonzero weight vanish (`TauCeti.MorseBottChart.mfderiv_eq_zero_iff`): the chart straightens the
critical set into the coordinate plane of the weight-zero coordinates, on which `f` is constant
(`TauCeti.MorseBottChart.apply_eq_of_mfderiv_eq_zero`). The existence of Morse–Bott charts at the
points of a Morse–Bott critical submanifold is in
`TauCeti.Geometry.Manifold.Morse.Bott.Chart.Existence`.

A constant function `c` has a Morse–Bott chart at every point, with all weights `0`
(`TauCeti.MorseBottChart.const`): every point is critical, and the whole space is the critical
submanifold. Its chart is the preferred chart translated to send the point to `0`, and the zero
field is the linear field of this chart.

Morse–Bott charts are the local models in which the negative gradient flow of a Morse–Bott
function is normalized: the linear field `z ↦ (-wᵢ zᵢ)ᵢ` is the negative gradient of the normal
form for the Euclidean metric of the coordinates, and its flow `z ↦ (e^{-wᵢ t} zᵢ)ᵢ` fixes the
coordinates along the critical submanifold and is linear in the normal ones. The pseudo-gradients
that are linear in such charts are in `TauCeti.Geometry.Manifold.Morse.Bott.PseudoGradient`.

## Main declarations

* `TauCeti.MorseBottChart`: a chart centred at a critical point in which the function is a
  diagonal quadratic form with weights in `{-1, 0, 1}`.
* `TauCeti.MorseBottChart.restr`, `TauCeti.MorseBottChart.neg`: restriction to an open
  neighbourhood of the centre, and the chart of `-f` with the opposite weights.
* `TauCeti.MorseBottChart.congr`: the same chart for a function agreeing with `f` on its source.
* `TauCeti.MorseBottChart.quadratic`: the quadratic normal form, with
  `TauCeti.MorseBottChart.eqOn_quadratic` and `TauCeti.MorseBottChart.contDiff_quadratic`.
* `TauCeti.MorseBottChart.contMDiffOn` and `TauCeti.MorseBottChart.contMDiffAt`: a function is
  smooth on the source of a Morse–Bott chart.
* `TauCeti.MorseBottChart.mvfderiv_apply`: the differential of `f` in a Morse–Bott chart.
* `TauCeti.MorseBottChart.mfderiv_eq_zero_iff`: the critical points in a Morse–Bott chart are the
  points whose coordinates of nonzero weight vanish.
* `TauCeti.MorseBottChart.const`: the Morse–Bott chart of a constant function at a point, with
  all weights `0`, and `TauCeti.MorseBottChart.coord_mfderiv_const_zero`: the zero field is linear
  in it.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (Morse–Bott functions and their gradient flows).
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {x : M}

variable (E) in
/-- A **Morse–Bott chart** for `f` at `x`: a chart of the maximal atlas, centred at `x`, together
with a linear change of coordinates `L : E ≃ (Fin n → ℝ)` and weights `wᵢ ∈ {-1, 0, 1}`, such that
on the source of the chart `f y = f x + (1/2) Σᵢ wᵢ (L (ψ y))ᵢ²`. The coordinates of weight `0`
run along the critical set and those of weight `±1` across it. -/
structure MorseBottChart (f : M → ℝ) (x : M) where
  /-- The chart. -/
  toChart : OpenPartialHomeomorph M E
  mem_maximalAtlas : toChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M
  mem_source : x ∈ toChart.source
  apply_self : toChart x = 0
  /-- The linear change of coordinates that diagonalizes the normal form. -/
  coord : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ)
  /-- The diagonal weights of the normal form: `0` along the critical set, `±1` across it. -/
  weight : Fin (Module.finrank ℝ E) → ℝ
  weight_eq_neg_one_or_eq_zero_or_eq_one : ∀ i, weight i = -1 ∨ weight i = 0 ∨ weight i = 1
  eq_quadratic : ∀ y ∈ toChart.source,
    f y = f x + (2 : ℝ)⁻¹ * ∑ i, weight i * (coord (toChart y) i) ^ 2

attribute [simp] MorseBottChart.mem_source MorseBottChart.apply_self

namespace MorseBottChart

variable (φ : MorseBottChart E f x)

section Restr

variable {s : Set M} (hs : IsOpen s) (hx : x ∈ s)

end Restr

section Congr

variable {g : M → ℝ} (h : EqOn f g φ.toChart.source)

end Congr

/-! ### The charts of a constant function -/

section Const

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]

variable (c : ℝ) (x : M)

end Const

end MorseBottChart

end TauCeti
