/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/WaveFrontSet/Sobolev/LineDeriv.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.SingularSupport
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.WaveFrontSet.LineDeriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds

/-!
# The Sobolev wave front set of a derivative

A derivative costs at most one order of Sobolev regularity, microlocally as well: for a complex
distribution `T` on an open subset `Ω` of a finite-dimensional real inner product space, a direction
`v` and a real `s`, the `H^(s - 1)` wave front set of `∂_{v} T` lies in the `H^s` wave front set of
`T`. Iterating, an iterated derivative `∂^{m}` of order `n` satisfies
`WF_(s - n)(∂^{m} T) ⊆ WF_s(T)`, and a differential operator `P` of order at most `k` with smooth
coefficients satisfies `WF_(s - k)(P T) ⊆ WF_s(T)`.
This is the differential-operator case of the order shift of `H^s` wave front sets under
pseudodifferential operators (Hörmander, *Lectures on Nonlinear Hyperbolic Differential
Equations*, §11.1).

Projecting to the base gives the corresponding statements for the `H^s` singular support: a
differential operator of order at most `k` maps distributions that are `H^s` near a point to
distributions that are `H^(s - k)` near that point
(`Distribution.IsLocallySobolevAt.sum_smul_smulLeftCLM_iteratedLineDerivOp`), that is, it maps
`H^s_loc` to `H^(s - k)_loc`.

The proof uses the formula `Distribution.localFourier_lineDerivOp`,

`(∂_{v} T) (φ e_η) = 2 π i ⟪v, η⟫ T (φ e_η) - T ((∂_{v} φ) e_η)`,

for a cutoff `φ` near a point at which `T` is microlocally `H^s`: there, every cutoff has weighted
localized Fourier transform square integrable on a fixed cone
(`Distribution.IsMicrolocallySobolevAt.exists_nhds_cone`), and `∂_{v} φ` is supported near the
point as well. The factor `⟪v, η⟫` is bounded by `‖v‖ ⟨η⟩`, where `⟨η⟩ = (1 + ‖η‖ ^ 2) ^ (1 / 2)`,
which is absorbed by the weight `⟨η⟩ ^ (s - 1) ⟨η⟩ = ⟨η⟩ ^ s`.

## Main results

* `Distribution.memLp_one_add_norm_sq_rpow_smul_localFourier_lineDerivOp`,
  `Distribution.memLp_one_add_norm_sq_rpow_smul_localFourier_iteratedLineDerivOp`: the order shift
  for the weighted localized Fourier transforms on a cone, uniformly over the cutoffs supported in
  a set.
* `Distribution.memLp_one_add_norm_sq_rpow_smul_localFourier_iteratedLineDerivOp_sub_prod_mul`:
  the localized Fourier transform of `∂^{m} T` is the symbol `∏ₗ 2πi ⟪m l, η⟫` times that of `T`,
  up to an error one order more regular.
* `Distribution.IsMicrolocallySobolevAt.lineDerivOp`,
  `Distribution.IsMicrolocallySobolevAt.iteratedLineDerivOp`: if `T` is microlocally `H^s` at
  `(x, ξ)`, then `∂_{v} T` is microlocally `H^(s - 1)` there, and an iterated derivative of order
  `n` is microlocally `H^(s - n)`.
* `Distribution.sobolevWaveFrontSet_lineDerivOp_subset`,
  `Distribution.sobolevWaveFrontSet_iteratedLineDerivOp_subset`: `WF_(s - 1)(∂_{v} T) ⊆ WF_s(T)`
  and `WF_(s - n)(∂^{m} T) ⊆ WF_s(T)`.
* `Distribution.IsMicrolocallySobolevAt.sum_smul_smulLeftCLM_iteratedLineDerivOp`,
  `Distribution.sobolevWaveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_subset`: a
  differential operator `P = ∑ i, c i g i ∂^{m i}` of order at most `k`, with smooth real
  coefficients `g i` and complex constants `c i`, maps microlocally `H^s` distributions to
  microlocally `H^(s - k)` ones, so `WF_(s - k)(P T) ⊆ WF_s(T)`.
* `Distribution.IsLocallySobolevAt.lineDerivOp`,
  `Distribution.IsLocallySobolevAt.iteratedLineDerivOp`,
  `Distribution.IsLocallySobolevAt.sum_smul_smulLeftCLM_iteratedLineDerivOp` and
  `Distribution.sobolevSingularSupport_sum_smul_smulLeftCLM_iteratedLineDerivOp_subset`: the same
  for local `H^s` regularity and the `H^s` singular support.

## References

* L. Hörmander, *Lectures on Nonlinear Hyperbolic Differential Equations*, Springer, 1997,
  §11.1 (the `H^s` wave front set and its behaviour under differential operators).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §8.1.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set TopologicalSpace TestFunction LineDeriv
open scoped Distributions Topology RealInnerProductSpace ContDiff

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}

/-- The polynomial factor of `Distribution.localFourier_lineDerivOp` costs one order of the
Sobolev weight: `⟨η⟩ ^ (s - 1) ‖2 π i ⟪v, η⟫‖ ≤ 2 π ‖v‖ ⟨η⟩ ^ s`. -/
private theorem weight_mul_norm_two_mul_pi_mul_I_mul_inner_le (s : ℝ) (v η : E) :
    (1 + ‖η‖ ^ 2) ^ ((s - 1) / 2) * ‖(2 * π * I * ⟪v, η⟫ : ℂ)‖ ≤
      2 * π * ‖v‖ * (1 + ‖η‖ ^ 2) ^ (s / 2) := by
  have hn : ‖(2 * π * I * ⟪v, η⟫ : ℂ)‖ = 2 * π * |⟪v, η⟫| := by
    simp [abs_of_pos pi_pos]
  -- `⟨η⟩ ^ (s - 1) ‖η‖ ≤ ⟨η⟩ ^ s`.
  have hw := Real.one_add_sq_rpow_mul_abs_le ‖η‖ (s - 1)
  rw [abs_norm, sub_add_cancel] at hw
  rw [hn]
  calc (1 + ‖η‖ ^ 2) ^ ((s - 1) / 2) * (2 * π * |⟪v, η⟫|)
      ≤ (1 + ‖η‖ ^ 2) ^ ((s - 1) / 2) * (2 * π * (‖v‖ * ‖η‖)) := by
        gcongr
        exact abs_real_inner_le_norm v η
    _ = 2 * π * ‖v‖ * ((1 + ‖η‖ ^ 2) ^ ((s - 1) / 2) * ‖η‖) := by
        ring
    _ ≤ 2 * π * ‖v‖ * (1 + ‖η‖ ^ 2) ^ (s / 2) := by
        gcongr

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **A derivative costs one order, uniformly over the cutoffs.** Suppose that, for every cutoff
`ψ` supported in `U`, the weighted localized Fourier transform
`η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) T (ψ e_η)` is square integrable on `Γ`. Then for every such cutoff the
same holds for `∂_{v} T` with the weight `(1 + ‖η‖ ^ 2) ^ ((s - 1) / 2)`. -/
theorem memLp_one_add_norm_sq_rpow_smul_localFourier_lineDerivOp {s : ℝ} {T : 𝓓'(Ω, ℂ)}
    {U Γ : Set E} (hL : ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U →
      MemLp (fun η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) • T.localFourier ψ η) 2 (volume.restrict Γ))
    (v : E) {ψ : 𝓓(Ω, ℂ)} (hψ : tsupport ψ ⊆ U) :
    MemLp (fun η ↦ (1 + ‖η‖ ^ 2) ^ ((s - 1) / 2) • (∂_{v} T).localFourier ψ η) 2
      (volume.restrict Γ) := by
  have h₁ := (hL ψ hψ).norm.const_mul (2 * π * ‖v‖)
  have h₂ := (hL (∂_{v} ψ) ((tsupport_lineDerivOp_subset ψ v).trans hψ)).norm
  refine (h₁.add h₂).of_le (((Function.hasTemperateGrowth_one_add_norm_sq_rpow E
    ((s - 1) / 2)).1.continuous.smul
      ((∂_{v} T).continuous_localFourier ψ)).aestronglyMeasurable) (.of_forall fun η ↦ ?_)
  have hw : 0 ≤ (1 + ‖η‖ ^ 2) ^ ((s - 1) / 2) := by positivity
  have hw' : 0 ≤ (1 + ‖η‖ ^ 2) ^ (s / 2) := by positivity
  have hle : (1 + ‖η‖ ^ 2) ^ ((s - 1) / 2) ≤ (1 + ‖η‖ ^ 2) ^ (s / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg η]) (by linarith)
  have key : ‖(∂_{v} T).localFourier ψ η‖ ≤
      ‖(2 * π * I * ⟪v, η⟫ : ℂ)‖ * ‖T.localFourier ψ η‖ + ‖T.localFourier (∂_{v} ψ) η‖ := by
    rw [localFourier_lineDerivOp, ← norm_mul]
    exact norm_sub_le _ _
  simp only [Pi.add_apply, norm_smul, Real.norm_of_nonneg hw, Real.norm_of_nonneg hw']
  rw [Real.norm_of_nonneg (by positivity)]
  calc (1 + ‖η‖ ^ 2) ^ ((s - 1) / 2) * ‖(∂_{v} T).localFourier ψ η‖
      ≤ (1 + ‖η‖ ^ 2) ^ ((s - 1) / 2) * ‖(2 * π * I * ⟪v, η⟫ : ℂ)‖ * ‖T.localFourier ψ η‖ +
          (1 + ‖η‖ ^ 2) ^ ((s - 1) / 2) * ‖T.localFourier (∂_{v} ψ) η‖ := by
        rw [mul_assoc, ← mul_add]
        gcongr
    _ ≤ 2 * π * ‖v‖ * (1 + ‖η‖ ^ 2) ^ (s / 2) * ‖T.localFourier ψ η‖ +
          (1 + ‖η‖ ^ 2) ^ (s / 2) * ‖T.localFourier (∂_{v} ψ) η‖ := by
        exact add_le_add (mul_le_mul_of_nonneg_right
          (weight_mul_norm_two_mul_pi_mul_I_mul_inner_le s v η) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
    _ = 2 * π * ‖v‖ * ((1 + ‖η‖ ^ 2) ^ (s / 2) * ‖T.localFourier ψ η‖) +
          (1 + ‖η‖ ^ 2) ^ (s / 2) * ‖T.localFourier (∂_{v} ψ) η‖ := by
        ring

/-- A derivative `∂_{v} T` of a distribution microlocally `H^s` at `(x, ξ)` is microlocally
`H^(s - 1)` there. -/
theorem IsMicrolocallySobolevAt.lineDerivOp {s : ℝ} {T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (h : T.IsMicrolocallySobolevAt s x ξ) (v : E) :
    (∂_{v} T).IsMicrolocallySobolevAt (s - 1) x ξ := by
  have hx : x ∈ Ω := h.mem
  obtain ⟨U, hU, Γ, hΓ, hξ, hcone, hL⟩ := h.exists_nhds_cone
  obtain ⟨ψ, hψ, hψx⟩ := exists_tsupport_subset_apply_eq (n := ⊤) hU hx (1 : ℂ)
  exact isMicrolocallySobolevAt_iff.2 ⟨ψ, by simp [hψx], Γ, hΓ, hξ, hcone,
    memLp_one_add_norm_sq_rpow_smul_localFourier_lineDerivOp hL v hψ⟩

/-! ### Local `H^s` regularity and the `H^s` singular support -/

section Local

variable {s : ℝ} {T : 𝓓'(Ω, ℂ)} {x : E}

end Local

end Distribution
