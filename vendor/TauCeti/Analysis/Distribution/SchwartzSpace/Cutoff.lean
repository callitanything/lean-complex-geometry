/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/SchwartzSpace/Cutoff.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.Cutoff
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Cutting off a Schwartz function

Let `χ : E → ℝ` be a smooth compactly supported function that equals `1` near the origin. For a
Schwartz function `f`, the truncations `x ↦ χ (R⁻¹ • x) • f x` are smooth and compactly supported,
and they converge to `f` in the Schwartz topology as `R → ∞`. Mathlib's
`SchwartzMap.dense_hasCompactSupport` gives the resulting density of compactly supported
functions in `𝓢(E, F)` when `E` is finite-dimensional.

This is how a statement proved for smooth compactly supported test functions is passed to Schwartz
test functions: any quantity controlled by finitely many Schwartz seminorms (for instance a
weighted sup norm of the Fourier transform) is approximated by its values on the truncations.

The estimate is explicit. If `h` is smooth with bounded derivatives and vanishes on the ball of
radius `ρ`, then every Schwartz seminorm of `h • f` is `O(ρ⁻¹)`: expand the derivatives of `h • f`
by the Leibniz rule; they vanish where `‖x‖ < ρ`, and where `‖x‖ ≥ ρ` trading one power of `‖x‖`
against `ρ⁻¹` bounds each term by a `(k + 1, ·)` seminorm of `f` divided by `ρ`. Suppose `χ = 1` on
the ball of radius `r` and `R ≥ 1`. The difference `f - χ (R⁻¹ • ·) • f` is
`(1 - χ (R⁻¹ • ·)) • f`, where `1 - χ (R⁻¹ • ·)` vanishes on the ball of radius `r R` and its
derivatives are bounded independently of `R`, so its `(k, n)` seminorm is `O(R⁻¹)`.

## Main results

* `SchwartzMap.seminorm_le_of_eq_smul_of_eq_zero`: the bound `seminorm k j (h • f) ≤ K / ρ` for a
  smooth `h` with bounded derivatives vanishing on the ball of radius `ρ`.
* `SchwartzMap.seminorm_sub_smulLeftCLM_comp_inv_smul_le`: the explicit bound
  `seminorm k n (f - χ (R⁻¹ • ·) • f) ≤ K / (r R)` for `R ≥ 1`.
* `SchwartzMap.tendsto_smulLeftCLM_comp_inv_smul_atTop`: the truncations converge to `f` in
  `𝓢(E, F)`.
* `SchwartzMap.tendsto_smulLeftCLM_comp_inv_smul_of_tendsto`: the truncations of a convergent
  family `g a → f` converge to `f` as the scales tend to `∞`, since the truncation operators are
  equicontinuous for `R ≥ 1`.
* `SchwartzMap.tendsto_fourierMultiplierCLM_comp_inv_smul_smulLeftCLM`: truncating in space and then
  applying the low-pass Fourier multiplier `χ (R⁻¹ • ·)` also converges to `f` as `R → ∞`. For a
  compactly supported `χ` this multiplier is convolution with an approximate identity, so these are
  the smoothed truncations used to regularize tempered distributions.
* `SchwartzMap.hasCompactSupport_smulLeftCLM_comp_inv_smul`: the truncations are compactly
  supported.
* `SchwartzMap.tendsto_seminorm_smulLeftCLM_comp_smul_sub_atTop_of_iteratedFDeriv_eq_zero`: if the
  derivatives of `f` of order at most `N` vanish at `x`, the seminorms of order at most `N` of the
  products `φ (t • (· - x)) • f` with shrinking cutoffs tend to zero as `t → ∞`.
* `SchwartzMap.tendsto_smulLeftCLM_contDiffBump`: the truncations `φ (R⁻¹ ·) • f` by a
  `ContDiffBump` converge to `f` as `R → ∞`, for complex-valued multipliers, and
  `SchwartzMap.tendsto_seminorm_smulLeftCLM_contDiffBump_of_iteratedFDeriv_eq_zero`: as `R → 0⁺`
  their seminorms of order at most `N` tend to zero when `f` is flat to order `N` at the origin.
* `ContDiffBump.lowPassSchwartz`: the low-pass symbol `φ (R⁻¹ ·)` of a `ContDiffBump`, as a
  complex Schwartz function, and `ContDiffBump.mul_lowPassSchwartz_of_support_subset`: it fixes
  every symbol supported in the closed ball of radius `R φ.rIn`.
* `ContDiffBump.fourierInv_lowPassSchwartz_apply`: its kernel is the `L¹`-normalised dilate
  `R^n 𝓕⁻ φ (R ·)` of the kernel at scale `1`.
* `ContDiffBump.integrable_fourierInv` and `ContDiffBump.integral_fourierInv`: the scale-one kernel
  is integrable and has integral one; `ContDiffBump.fourier_fourierInv`: its Fourier transform is
  the bump function.
* Mathlib's `SchwartzMap.dense_hasCompactSupport`: compactly supported functions are dense in
  `𝓢(E, F)` for finite-dimensional `E`.
* `IsCompact.exists_schwartzMap_cutoff`: a compact subset `K` of an open set `U` has a compactly
  supported Schwartz cutoff `χ : 𝓢(E, ℂ)` with support in `U` and equal to `1` near `K`.
* `IsCompact.exists_schwartzMap_support_subset_ball_and_eq_one`: for compact sets `K` and `L`
  there is a Schwartz function supported in a ball about `0` and equal to `1` on the differences
  `K - L`.
* `SchwartzMap.hasSum_smulLeftCLM_latticeBump_sub`: the partition of unity `∑ⱼ χ(· - j) = 1` by the
  integer translates of `TauCeti.latticeBump n` cuts a Schwartz function on `ℝⁿ` into pieces whose
  series converges to it in `𝓢(ℝⁿ, F)`. The partial sums are `f` times `∑_{j ∈ s} χ(· - j)`, which
  equals `1` on a large ball and has derivatives bounded independently of `s`, so the same
  estimate as for the truncations applies.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Section 7.1.
-/

public section

open Filter Metric Set
open scoped ContDiff Topology SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

namespace SchwartzMap

variable {χ : E → ℝ}

section ShrinkingCutoff

variable [FiniteDimensional ℝ E]

end ShrinkingCutoff

section Truncation

variable [FiniteDimensional ℝ E] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The low-pass truncations `φ (R⁻¹ ·) • f` of a Schwartz function by a `ContDiffBump`, for
complex-valued multipliers, converge to `f` in the Schwartz topology along any family of scales
`R → ∞`. -/
theorem tendsto_smulLeftCLM_contDiffBump {α : Type*} {l : Filter α} {R : α → ℝ}
    (hR : Tendsto R l atTop) (φ : ContDiffBump (0 : E)) (f : 𝓢(E, G)) :
    Tendsto (fun a ↦ smulLeftCLM G (fun ξ ↦ (φ ((R a)⁻¹ • ξ) : ℂ)) f) l (𝓝 f) := by
  have hφ : (⇑φ).HasTemperateGrowth := φ.hasCompactSupport.hasTemperateGrowth φ.contDiff
  have h := (tendsto_smulLeftCLM_comp_smul (𝕜 := ℝ) f
    (g := φ.hasCompactSupport.toSchwartzMap φ.contDiff) φ.eventuallyEq_one.eq_of_nhds).comp
    (tendsto_inv_atTop_zero.comp hR)
  refine h.congr fun a ↦ ?_
  have hc : (fun ξ ↦ φ ((R a)⁻¹ • ξ)).HasTemperateGrowth := by fun_prop
  simp only [Function.comp_apply, HasCompactSupport.toSchwartzMap_toFun]
  rw [← smulLeftCLM_ofReal ℂ hc,
    RCLike.ofReal_eq_complex_ofReal]

end Truncation

section FourierMultiplier

open FourierTransform

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

end FourierMultiplier

section Lattice

open TauCeti

variable {n : ℕ}

end Lattice

end SchwartzMap

namespace ContDiffBump

variable [FiniteDimensional ℝ E] (φ : ContDiffBump (0 : E))

section FourierKernel

open FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (φ : ContDiffBump (0 : E))

end FourierKernel

end ContDiffBump

/-- A compact subset `K` of an open set `U` of a finite-dimensional space has a compactly supported
Schwartz cutoff, with topological support in `U` and equal to `1` on a neighbourhood of `K`. -/
theorem IsCompact.exists_schwartzMap_cutoff [FiniteDimensional ℝ E] {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : 𝓢(E, ℂ), HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
  obtain ⟨ψ, hψ, -, hψ1, hψc, hψU⟩ := hK.exists_contDiff_cutoff hU hKU
  have hc : HasCompactSupport fun x ↦ (ψ x : ℂ) := hψc.comp_left Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ fun x ↦ (ψ x : ℂ) := Complex.ofRealCLM.contDiff.comp hψ
  have hχ : ⇑(hc.toSchwartzMap hd) = fun x ↦ (ψ x : ℂ) := funext (hc.toSchwartzMap_toFun hd)
  refine ⟨hc.toSchwartzMap hd, by rwa [hχ], ?_, ?_⟩
  · rw [hχ]
    exact (tsupport_comp_subset Complex.ofReal_zero ψ).trans hψU
  filter_upwards [subset_interior_iff_mem_nhdsSet.1 hψ1] with x hx
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
  rw [hχ]
  simp [hx]
