/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Instances/Icc.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Smooth time maps into the unit interval

The reflection `t ↦ 1 - t` and the multiplication `(s, t) ↦ s t` are smooth for the
manifold-with-boundary structure of the unit interval. The smooth transition function also gives
smooth interval-valued maps: `unitInterval.smoothTransition`, the smooth transition function
itself as a map into the unit interval, is smooth (`ContMDiff.smoothTransition`), and so is the
collared transition
`TauCeti.collaredSmoothTransitionUnit`, which is `0` up to time `1 / 4` and `1` from time
`3 / 4` on; its derivative is smooth and vanishes outside `[1 / 4, 3 / 4]`. Run at double speed
on each half of the interval it gives the time maps
`TauCeti.collaredFirstHalf` and `TauCeti.collaredSecondHalf` of a stationary-time concatenation,
which glue two `C^n` maps on `M × [0, 1]` agreeing at the seam into a `C^n` map
(`ContMDiff.glue_collaredHalves`). Convex combinations of smooth interval-valued maps are smooth
(`ContMDiff.convexComb`). The inclusion `[a, b] → ℝ` is the bundled `C^n` map
`ContMDiffMap.subtypeValIcc`, and the map `(x, t) ↦ (t, x)` from `M × [a, b]` to `ℝ × M` is
`C^n` (`TauCeti.contMDiff_subtypeVal_snd_prodMk_fst`). These support reversal, rescaling,
straight-line homotopies and stationary-time concatenation of smooth isotopies.

The constructions reuse Mathlib’s interval immersion and `Real.smoothTransition`.
The preferred interval charts also expose their actual affine coordinate formulas and the
within-range derivatives of the inclusion composed with their inverses. The derivative of the
inclusion is invertible at every point, including both endpoints. At interior points the projection
`ℝ → [a, b]` is differentiable and sends the unit vector of `ℝ` to that of the interval, and the
map `(s, t) ↦ (γ s, t)` from the plane to `M × [a, b]` has the product derivative.

The source of the preferred chart is `[a, b)` for the left chart and `(a, b]` for the right chart
(`TauCeti.mem_extChartAt_Icc_source_iff`), equivalently the points whose coordinate is below
`b - a` (`TauCeti.mem_extChartAt_Icc_source_iff_apply_zero_lt`).

Both preferred charts send their endpoints to `0` (`extChartAt_Icc_bot`, `extChartAt_Icc_top`).
The unit tangent vector `1` of the interval has the chart sign as its coordinate in its own chart
(`TauCeti.one_tangentSpace_Icc_apply`), and the unit vector field `t ↦ 1` is a smooth section of
the tangent bundle, including at both endpoints (`TauCeti.contMDiff_one_tangentSpace_Icc`).
-/

public section

open scoped Manifold ContDiff

namespace unitInterval

end unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {f : M → ℝ}

namespace ContMDiffMap

end ContMDiffMap

namespace TauCeti

/-- The map `(x, t) ↦ (t, x)` from the cylinder `M × [x₀, x₁]` to `ℝ × M` is smooth. Composing a
homotopy `F : ℝ × M → N` with it gives its restriction `Φ (x, t) = F (t, x)` to the cylinder. -/
theorem contMDiff_subtypeVal_snd_prodMk_fst {x₀ x₁ : ℝ} [Fact (x₀ < x₁)] :
    ContMDiff (I.prod (𝓡∂ 1)) (𝓘(ℝ).prod I) n fun p : M × Set.Icc x₀ x₁ ↦ ((p.2 : ℝ), p.1) :=
  (contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk contMDiff_fst

section Eventually

open Filter Topology

end Eventually

end TauCeti

section Glue

open TauCeti Set Filter
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

end Glue

open Set Filter WithLp
open scoped Topology

namespace TauCeti

variable {a b : ℝ} [hab : Fact (a < b)]

end TauCeti

namespace unitInterval

end unitInterval
