/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/TestFunction/Inner.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.MeasureTheory.Measure.OpenPos
public import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Inner-product pairings and Riesz transport on test functions

Let `Ω` be an open set of a real normed space `E` and `V` a real inner product space. A test
function `φ ∈ 𝓓(Ω, V)` pairs with a field `w : E → V` through the inner product, and the integrals
`∫ ⟪φ, w⟫` are the natural way to test a vector-valued equation. This file records that these
pairings, and those with the coordinate derivatives of `φ`, are integrable for locally integrable
`w`, and proves the fundamental lemma of the calculus of variations in this form: a locally
integrable field is determined almost everywhere on `Ω` by its pairings with `𝓓(Ω, V)`.

For real or complex Hilbert coefficients, `TestFunction.rieszEquiv` is a real continuous
linear equivalence to dual-valued tests, conjugating the coefficient scalar action. The original
test topologies and every finite regularity order and infinity are retained.
`TestFunction.eq_of_forall_integral_inner_eq` separates tests by their spatial inner pairings
for any Borel measure finite on compact sets and positive on nonempty open sets; it needs no
completeness of the coefficient space.

## Main results

* `TestFunction.integrable_inner`: `x ↦ ⟪φ x, w x⟫` is integrable for `w` locally integrable
  on `Ω`.
* `TestFunction.integrable_inner_fderiv`: `x ↦ ⟪∂_v φ x, w x⟫` is integrable for `w` locally
  integrable on `Ω`.
* `TauCeti.ae_eq_of_forall_integral_inner_eq`: two locally integrable fields with the same
  pairings against every `φ ∈ 𝓓(Ω, V)` agree almost everywhere on `Ω`. The target `V` need only
  be complete; the proof tests against `ψ • c` for scalar test functions `ψ` and a constant
  vector `c`.
* `TauCeti.ae_eq_of_forall_integral_inner_eq_rclike`: the same for fields valued in an inner
  product space over `𝕜 = ℝ` or `ℂ`, paired through the `𝕜`-valued inner product.
* `TauCeti.eq_of_forall_integral_inner_eq_of_continuous`: two continuous fields with the same
  pairings `∫ ⟪φ, ·⟫_𝕜` against every test function on `E` are equal, for a measure finite on
  compact sets and charging every nonempty open set.
-/

public section

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace ContDiff Distributions

section RealPairings

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace TestFunction

end TestFunction

namespace TauCeti

variable [CompleteSpace V] [FiniteDimensional ℝ E] [BorelSpace E]

end TauCeti

end RealPairings

noncomputable section

open TopologicalSpace ComplexConjugate MeasureTheory
open scoped Distributions

namespace TestFunction

variable {𝕜 E V : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  {n : ℕ∞} {Ω : Opens E}

omit [CompleteSpace V] in
/-- Native tests are separated by their spatial Hilbert pairings. The measure need only be
finite on compact sets and charge every nonempty open set; no finite-dimensional base is needed. -/
theorem eq_of_forall_integral_inner_eq [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ] {f g : 𝓓^{n}(Ω, V)}
    (h : ∀ u : 𝓓^{n}(Ω, V), (∫ x, inner 𝕜 (u x) (f x) ∂μ) =
      ∫ x, inner 𝕜 (u x) (g x) ∂μ) : f = g := by
  have hint (a b : 𝓓^{n}(Ω, V)) : Integrable (fun x ↦ inner 𝕜 (a x) (b x)) μ :=
    (a.continuous.inner b.continuous).integrable_of_hasCompactSupport
      (a.hasCompactSupport.mono fun x hx hz ↦ hx (by simp [hz]))
  let d := f - g
  have hz : (∫ x, inner 𝕜 (d x) (d x) ∂μ) = 0 := by
    have he (x : E) : inner 𝕜 (d x) (d x) =
        inner 𝕜 (d x) (f x) - inner 𝕜 (d x) (g x) := inner_sub_right _ _ _
    simp_rw [he]
    rw [integral_sub (hint d f) (hint d g), h d, sub_self]
  have hi : Integrable (fun x ↦ ‖d x‖ ^ 2) μ :=
    (d.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (by
        have hc := d.hasCompactSupport.comp_left
          (g := fun v : V ↦ ‖v‖ ^ 2) (by simp)
        exact hc)
  have hnorm : (∫ x, ‖d x‖ ^ 2 ∂μ) = 0 := by
    have hr := congrArg (RCLike.re : 𝕜 → ℝ) hz
    rw [← integral_re (hint d d)] at hr
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow, map_zero] using hr
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg ‖d x‖) hi).mp hnorm
  have hdz : (d : E → V) =ᵐ[μ] 0 := by
    filter_upwards [hae] with x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  have hde : (d : E → V) = 0 := (d.continuous.ae_eq_iff_eq μ continuous_zero).mp hdz
  apply sub_eq_zero.mp
  apply TestFunction.ext
  intro x
  exact congrFun hde x

end TestFunction
