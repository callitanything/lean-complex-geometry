/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/ProperSupport/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.Quantization
import TauCeti.Analysis.Calculus.CoordinateDeriv.ParametricIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution

/-!
# Cutting off the kernel of a pseudodifferential operator near the diagonal

Let `b` be a symbol of order `m` on `ℝⁿ`, whose quantization `Op(b)` has the distribution kernel
`K_b(x, y) = (2π)⁻ⁿ ∫ exp(i ⟪x - y, ξ⟫) b(x, ξ) dξ`. The support of `K_b` can be all of
`ℝⁿ × ℝⁿ`: then `Op(b)` does not preserve compact supports, and its output near `x` depends on the
input far from `x`. Multiplying the kernel by `χ(x - y)`, for a Schwartz function `χ`, gives the
operator `u ↦ Op(b)(χ(x - ·) u)(x)`. This file shows that it is again a quantization: of the
symbol of order `m`

`c(x, ξ) = ∫ 𝓕χ(θ) b(x, ξ - 2πθ) dθ`

(`TauCeti.Symbol.kernelCutoff χ b`), the convolution of the frequency slice of `b` with the Fourier
transform of `χ`. When `χ` has compact support, the kernel `χ(x - y) K_b(x, y)` of `Op(c)` vanishes
unless `x - y` lies in the support of `χ`: the operator `Op(c)` is properly supported. When `χ`
equals `1` near the origin, `c` differs from `b` by a smoothing symbol: the part of the kernel
removed, `(1 - χ(x - y)) K_b(x, y)`, vanishes near the diagonal, where all the singularity of
`K_b` lies.

So every pseudodifferential operator is a properly supported one, with kernel supported within
any prescribed distance `ε > 0` of the diagonal, up to an operator with a smoothing symbol
(`TauCeti.Symbol.exists_isSmoothing_sub_and_hasPropagationLE`). Properly supported
operators preserve compact supports, so they can be composed when the symbols have no compact
spatial support, and they are the pieces that are patched together on manifolds.

## Main declarations

* `TauCeti.Symbol.kernelCutoff χ b`: the symbol `c` above, with its derivatives
  `TauCeti.Symbol.spatialDeriv_kernelCutoff` and `TauCeti.Symbol.frequencyDeriv_kernelCutoff`;
  it keeps compact spatial support (`TauCeti.Symbol.HasCompactSpatialSupport.kernelCutoff`).
* `TauCeti.Symbol.quantizeSchwartzValue_kernelCutoff`: `Op(c) u (x) = Op(b)(χ(x - ·) u)(x)`.
  The weight `χ(x - ·)` is the Schwartz function `TauCeti.Symbol.kernelCutoffWeight χ x`, with
  Fourier transform `𝐞(-⟪x, t⟫) 𝓕χ(-t)` (`TauCeti.Symbol.fourier_kernelCutoffWeight_apply`).
* `TauCeti.Symbol.quantizeSchwartzValue_kernelCutoff_congr`: `Op(c) u (x)` only depends on `u`
  on the set of `y` with `χ(x - y) ≠ 0`.
* `TauCeti.Symbol.quantizeSchwartzValue_kernelCutoff_smulLeft`: the kernel cutoff of `φ b`
  quantizes at `x` to `φ(x) Op(b) u (x)` if `χ(x - ·) = 1` on the support of `u`.
* `TauCeti.Symbol.support_quantizeSchwartzValue_kernelCutoff_subset` and
  `TauCeti.Symbol.hasCompactSupport_quantizeSchwartzValue_kernelCutoff`: the support of
  `Op(c) u` lies in the sum of the supports of `u` and `χ`, so for compactly supported `χ` the
  operator `Op(c)` preserves compact supports.
* `TauCeti.Symbol.HasNearDiagonalKernel a R`: the kernel of `Op(a)` is supported within distance
  `R` of the diagonal, that is, `Op(a) u (x) = 0` whenever `u` vanishes on the ball of radius `R`
  about `x`. It persists for larger `R` (`TauCeti.Symbol.HasNearDiagonalKernel.mono`), it forces
  `a = 0` for `R ≤ 0` (`TauCeti.Symbol.HasNearDiagonalKernel.eq_zero_of_nonpos`), and such
  an `Op(a)` does not enlarge the support of its input by more than `R`
  (`TauCeti.Symbol.HasNearDiagonalKernel.tsupport_quantizeSchwartzValue_subset`). The kernel
  cutoff by a `χ` supported in that ball has this property
  (`TauCeti.Symbol.hasNearDiagonalKernel_kernelCutoff`), and so has `L ∘ a ∘ K` for constant
  maps `L`, `K` of the fibres (`TauCeti.Symbol.HasNearDiagonalKernel.map`). For compact sets `K`,
  `L` there is such a `χ` equal to `1` on `K - L`
  (`IsCompact.exists_schwartzMap_support_subset_ball_and_eq_one`).
* `TauCeti.Symbol.isSmoothing_kernelCutoff_sub`: if `χ = 1` near `0`, then `c - b` is smoothing.
* `TauCeti.Symbol.HasNearDiagonalKernel.quantizeSchwartzValue_kernelCutoff_eq`: a cutoff
  equal to one on the full propagation ball preserves quantization, and hence the symbol
  (`TauCeti.Symbol.HasNearDiagonalKernel.kernelCutoff_eq`).
* `TauCeti.Symbol.HasPropagationLE a ε`: `Op(a) u (x) = 0` whenever `u` vanishes on the ball of
  radius `ε` about `x`. Then `Op(a) u (x)` only depends on `u` near `x`
  (`TauCeti.Symbol.HasPropagationLE.quantizeSchwartzValue_congr`) and `Op(a)` preserves compact
  supports (`TauCeti.Symbol.HasPropagationLE.hasCompactSupport_quantizeSchwartzValue`). The kernel
  cutoff by a `χ` supported in the ball of radius `ε` has propagation at most `ε`
  (`TauCeti.Symbol.hasPropagationLE_kernelCutoff`), and multiplication operators have
  propagation at most every `ε > 0` (`TauCeti.Symbol.hasPropagationLE_ofSpatial`,
  `TauCeti.Symbol.hasPropagationLE_const`).
* `TauCeti.Symbol.exists_isSmoothing_sub_and_hasPropagationLE`: for every `ε > 0`, every symbol is,
  up to a smoothing symbol, a symbol of propagation at most `ε`.
* `TauCeti.Symbol.exists_isSmoothing_sub_and_hasNearDiagonalKernel`: for every `ε > 0`, every
  symbol is, up to a smoothing symbol, a symbol whose kernel is supported within distance `ε` of
  the diagonal.

## Proof outline

Peetre's inequality `⟨ξ - 2πθ⟩^m ≤ C ⟨ξ⟩^m ⟨θ⟩^|m|` and the rapid decay of `𝓕χ` bound the
integrand of `c` by an integrable function of `θ` times `⟨ξ⟩^m`, locally uniformly in `x`.
Differentiating under the integral sign, the derivatives of `c` in `x_j` and `ξ_j` are the
symbols built from `∂_{x_j} b` and `∂_{ξ_j} b`, which gives smoothness and the symbol estimates.

The quantization formula follows from the convolution formula for `𝓕(χ(x - ·) u)`, one use of
Fubini's theorem and a change of frequency.

For the smoothing statement, interpolate by `c_s(x, ξ) = ∫ 𝓕χ(θ) b(x, ξ - sθ) dθ`, `s ∈ [0, 2π]`.
By Fourier inversion `c_0 = χ(0) b`, and differentiating in `s`, using
`θⱼ 𝓕χ(θ) = (2πi)⁻¹ 𝓕(∂ⱼχ)(θ)`, the derivative of `c_s` is `-(2πi)⁻¹ ∑ⱼ` of the same
construction for `∂ⱼχ` and `∂_{ξ_j} b`, a symbol of order `m - 1`. If `χ` is constant near `0`,
then every `∂ⱼχ` vanishes near `0`, so it is again constant near `0`, with value `0` there. By
induction and the mean value inequality, `c_s - χ(0) b` has order `m - N` for every `N`, uniformly
in `s ∈ [0, 2π]`.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (1.21)–(1.28).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Filter
open scoped ContDiff RealInnerProductSpace SchwartzMap Topology Pointwise LineDeriv

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

/-! ### The integrand -/

section Integrand

variable (χ : 𝓢(CoordinateSpace n, ℂ))

end Integrand

/-! ### The coefficient -/

section Coefficient

variable (χ : 𝓢(CoordinateSpace n, ℂ))

end Coefficient

/-! ### The kernel cutoff -/

section KernelCutoff

variable (χ : 𝓢(CoordinateSpace n, ℂ))

end KernelCutoff

/-! ### Kernels supported near the diagonal -/

/-- **The kernel of `Op(a)` is supported within distance `R` of the diagonal**: `Op(a) u (x) = 0`
whenever the Schwartz function `u` vanishes on the open ball of radius `R` about `x`. For `R > 0`
this says equivalently that the distribution kernel `K_a(x, y)` is supported in `{‖x - y‖ ≤ R}`,
that is, vanishes for `‖x - y‖ > R`. For `R ≤ 0` the ball is empty, so the predicate forces
`Op(a) = 0`: a differential operator, whose kernel lives on the diagonal, satisfies it for every
`R > 0` but not for `R = 0` unless it is zero. Such an operator is properly supported: it sends a
function supported in a closed set `K` to one supported in the closed `R`-neighbourhood of `K`, and
its formal adjoint does the same. -/
def HasNearDiagonalKernel (a : Symbol n V W m) (R : ℝ) : Prop :=
  ∀ (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n), (∀ y ∈ Metric.ball x R, u y = 0) →
    quantizeSchwartzValue a.coefficient u x = 0

/-- Unfolding `TauCeti.Symbol.HasNearDiagonalKernel`. -/
theorem hasNearDiagonalKernel_iff {a : Symbol n V W m} {R : ℝ} :
    a.HasNearDiagonalKernel R ↔ ∀ (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n),
      (∀ y ∈ Metric.ball x R, u y = 0) → quantizeSchwartzValue a.coefficient u x = 0 :=
  Iff.rfl

/-- **Constant maps of the fibres keep the kernel near the diagonal.** If `Φ` acts on the
coefficients by `T ↦ L ∘ T ∘ K` for continuous linear maps `L` and `K`, then `Op(a.map Φ)` has
kernel supported within distance `R` of the diagonal whenever `Op(a)` does. -/
theorem HasNearDiagonalKernel.map [CompleteSpace V] [CompleteSpace W] {V' W' : Type*}
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [CompleteSpace V'] [NormedAddCommGroup W']
    [NormedSpace ℂ W'] [CompleteSpace W'] {a : Symbol n V W m} {R : ℝ}
    (ha : a.HasNearDiagonalKernel R) {Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')} (L : W →L[ℂ] W')
    (K : V' →L[ℂ] V) (hΦ : ∀ T, Φ T = L ∘L T ∘L K) : (a.map Φ).HasNearDiagonalKernel R :=
  fun u x hu ↦ by
    rw [coefficient_map_eq_comp_comp L K hΦ, quantizeSchwartzValue_comp_comp,
      ha _ x fun y hy ↦ by simp [hu y hy], map_zero]

/-- An operator with kernel supported within distance `R` of the diagonal vanishes outside the
closed `R`-neighbourhood of the support of its input. -/
theorem HasNearDiagonalKernel.quantizeSchwartzValue_eq_zero_of_notMem {a : Symbol n V W m}
    {R : ℝ} (ha : a.HasNearDiagonalKernel R) {u : 𝓢(CoordinateSpace n, V)}
    {x : CoordinateSpace n} (hx : x ∉ Metric.cthickening R (tsupport u)) :
    quantizeSchwartzValue a.coefficient u x = 0 :=
  hasNearDiagonalKernel_iff.1 ha u x fun y hy ↦ image_eq_zero_of_notMem_tsupport fun hyu ↦
    hx (Metric.mem_cthickening_of_dist_le x y R _ hyu (Metric.mem_ball'.1 hy).le)

/-- **Proper support.** An operator with kernel supported within distance `R` of the diagonal
does not enlarge the support of its input by more than `R`. -/
theorem HasNearDiagonalKernel.tsupport_quantizeSchwartzValue_subset {a : Symbol n V W m}
    {R : ℝ} (ha : a.HasNearDiagonalKernel R) (u : 𝓢(CoordinateSpace n, V)) :
    tsupport (quantizeSchwartzValue a.coefficient u) ⊆ Metric.cthickening R (tsupport u) :=
  closure_minimal (fun _ hx ↦ by_contra fun h ↦ hx (ha.quantizeSchwartzValue_eq_zero_of_notMem h))
    Metric.isClosed_cthickening

/-! ### The quantization of the kernel cutoff -/

section Quantization

variable (χ : 𝓢(CoordinateSpace n, ℂ))

variable [CompleteSpace V] [CompleteSpace W]

end Quantization

/-! ### Operators of finite propagation -/

section Propagation

variable {m' : ℝ} {a b : Symbol n V W m} {ε ε' : ℝ}

/-- A symbol `a` has **propagation at most `ε`** if `Op(a) u (x) = 0` whenever the Schwartz
function `u` vanishes on the open ball of radius `ε` about `x`. Then the value of `Op(a) u` at `x`
only depends on `u` near `x` (`TauCeti.Symbol.HasPropagationLE.quantizeSchwartzValue_congr`), and
`Op(a) u` is supported within distance `ε` of the support of `u`
(`TauCeti.Symbol.HasPropagationLE.tsupport_quantizeSchwartzValue_subset`): the distribution kernel
of `Op(a)` is supported in the closed `ε`-neighbourhood of the diagonal, so `Op(a)` is properly
supported. -/
def HasPropagationLE (a : Symbol n V W m) (ε : ℝ) : Prop :=
  ∀ (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n), (∀ y ∈ Metric.ball x ε, u y = 0) →
    quantizeSchwartzValue a.coefficient u x = 0

theorem hasPropagationLE_iff : a.HasPropagationLE ε ↔
    ∀ (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n), (∀ y ∈ Metric.ball x ε, u y = 0) →
      quantizeSchwartzValue a.coefficient u x = 0 :=
  Iff.rfl

end Propagation

/-! ### The kernel cutoff differs from the symbol by a smoothing symbol -/

section Smoothing

variable [CompleteSpace W]

variable (χ : 𝓢(CoordinateSpace n, ℂ))

end Smoothing

end Symbol

end TauCeti
