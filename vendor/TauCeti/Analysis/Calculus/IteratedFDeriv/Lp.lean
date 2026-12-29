/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/IteratedFDeriv/Lp.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Iterated derivative seminorms: linear changes of variables and the Euclidean Hessian

Composing a vector-valued function with a linear automorphism `e` multiplies the `Lᵖ` seminorm
of its `i`-th derivative by at most `‖e‖ ^ i * |det e|^(-1 / p)`. The estimate compares a set
with its preimage under `e`, works against any additive Haar measure on a finite-dimensional
real normed space, and requires no differentiability of the function. Only the derivative of
the composite must be a.e. strongly measurable on the preimage. Against any measure, the `i`-th
derivative of `f ∘ e` is in `Lᵖ` exactly when that of `f` read through `e` is, and their real
`Lᵖ` norms differ by at most the factors `‖e‖ ^ i` and `‖e⁻¹‖ ^ i`
(`ContinuousLinearEquiv.memLp_iteratedFDeriv_comp_right_iff`,
`ContinuousLinearEquiv.lpNorm_iteratedFDeriv_comp_right_le`,
`ContinuousLinearEquiv.lpNorm_iteratedFDeriv_le_pow_mul_lpNorm_iteratedFDeriv_comp_right`).

For a finite-dimensional real normed space it also records finiteness and change-of-variables
bounds for iterated derivatives of a `Cᵏ` function on bounded sets. The `Lᵖ` norm of `Dᵏu` on a
bounded measurable set whose closure lies where `u` is `Cᵏ` is finite
(`MeasureTheory.Measure.eLpNorm_iteratedFDeriv_ne_top_of_closure_subset`), in particular the `L²`
norm of `D²u` on a thickening of a bounded set
(`MeasureTheory.Measure.eLpNorm_iteratedFDeriv_two_thickening_ne_top`). For any measurable set
`T`, the `L²` norm of `D²(u ∘ e)` on a subset of `e ⁻¹' T` is controlled by that of `D²u` on `T`,
through the ellipticity constants of `e`
(`MeasureTheory.Measure.toReal_eLpNorm_iteratedFDeriv_two_comp_le`).

On a finite-dimensional inner product space with an additive Haar measure, the Hessian of a
function supported in a closed ball, continuous on a measurable set `s` and with all second partial
derivatives along an orthonormal basis bounded by `B` on `s`, is in `Lᵖ` on `s`, with norm at most
the `1/p`-th power of the measure of the ball times `(card ι)² B`
(`Measure.memLp_and_toReal_eLpNorm_iteratedFDeriv_two_le_of_support_subset_closedBall`).

The iterated derivatives of order at most `k` of a compactly supported `C^k` function are in every
`Lᵖ`, also when evaluated on fixed directions (`ContDiff.memLp_iteratedFDeriv_of_hasCompactSupport`,
`ContDiff.memLp_iteratedFDeriv_apply_of_hasCompactSupport`). On a proper space, those of a `C^k`
function are in every `Lᵖ` of a measure restricted to a bounded set of finite measure
(`ContDiff.memLp_iteratedFDeriv_restrict_of_isBounded_of_measure_ne_top`), and those of sums,
differences and constant multiples of `C^k` functions are in `Lᵖ` when those of the functions are
(`ContDiff.memLp_iteratedFDeriv_add`, `ContDiff.memLp_iteratedFDeriv_sub`,
`MeasureTheory.MemLp.iteratedFDeriv_const_smul`). For a continuous bilinear map `B`,
the Leibniz rule and Hölder's inequality bound the `Lᵖ` norm of `D^k (B (u, v))` by a binomial sum
of products of `Lᵠ` norms of `D^i u` and `Lʳ` norms of `D^(k-i) v`
(`ContinuousLinearMap.eLpNorm_iteratedFDeriv_le_of_bilinear`). The derivative of the `k`-th
derivative has the `Lᵖ` norm of the `(k + 1)`-th derivative, for any function and any measure
(`TauCeti.eLpNorm_fderiv_iteratedFDeriv`, `TauCeti.lpNorm_fderiv_iteratedFDeriv`), so the
derivatives of a directional derivative `y ↦ Df(y) v` are in `Lᵖ` with those of `f`
(`MeasureTheory.MemLp.iteratedFDeriv_fderiv_apply`), and the zeroth
derivative has the `Lᵖ` norm of the function and lies in `Lᵖ`, or is integrable, exactly when
the function does (`TauCeti.eLpNorm_iteratedFDeriv_zero`, `TauCeti.lpNorm_iteratedFDeriv_zero`,
`TauCeti.memLp_iteratedFDeriv_zero_iff`, `TauCeti.integrable_iteratedFDeriv_zero_iff`). If a
function and its derivative are in `Lᵖ`, so are its iterated derivatives through order one
(`TauCeti.memLp_iteratedFDeriv_le_one`).
-/

public section

namespace ContinuousLinearEquiv

open MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section Measure

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E G F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {m : MeasurableSpace G} {μ : Measure G} {p : ℝ≥0∞}

end Measure

end ContinuousLinearEquiv

namespace MeasureTheory.Measure

open Metric Set
open scoped ENNReal

section Thickening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)

end Thickening

section InnerHessian

end InnerHessian

end MeasureTheory.Measure

section CompactSupport

open MeasureTheory
open scoped ENNReal

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {N : WithTop ℕ∞} {n : ℕ} {u : E → F} {p : ℝ≥0∞}

end CompactSupport

section BoundedSet

open MeasureTheory
open scoped ENNReal

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {N : WithTop ℕ∞} {n : ℕ} {u : E → F}

end BoundedSet

section Algebra

open MeasureTheory
open scoped ENNReal

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace E] {μ : Measure E} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {N : WithTop ℕ∞} {n : ℕ} {u v : E → F} {p : ℝ≥0∞}

end Algebra

namespace TauCeti

open MeasureTheory

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The zeroth derivative of a function is in `Lᵖ` exactly when the function is, since the two
have the same `eLpNorm`. -/
theorem memLp_iteratedFDeriv_zero_iff {f : E → F} {p : ENNReal} {μ : Measure E} :
    MemLp (iteratedFDeriv 𝕜 0 f) p μ ↔ MemLp f p μ := by
  rw [iteratedFDeriv_zero_eq_comp]
  exact LipschitzWith.memLp_comp_iff_of_antilipschitz
    (continuousMultilinearCurryFin0 𝕜 E F).symm.lipschitzWith
    (continuousMultilinearCurryFin0 𝕜 E F).symm.antilipschitzWith (map_zero _)

end TauCeti

section Bilinear

open MeasureTheory
open scoped ENNReal NNReal

variable {𝕜 E F G H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

end Bilinear
