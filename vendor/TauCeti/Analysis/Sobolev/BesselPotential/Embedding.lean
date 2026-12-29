/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Sobolev/BesselPotential/Embedding.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Sobolev embeddings of `H^s(ℝⁿ)` into `C₀(ℝⁿ)` and `C^k(ℝⁿ)`

Let `E` be a finite-dimensional real inner product space of dimension `n`. A function in the
`L²` Sobolev space of order `s > n / 2` on `E` agrees almost everywhere with a continuous function
vanishing at infinity, and

`|u(x)| ≤ C ‖u‖_{H^s}` for almost every `x`,

with `C` the `L²` norm of `(1 + ‖ξ‖ ^ 2) ^ (-s / 2)`. If `s > k + n / 2`, this continuous
representative is `C^k`, its derivatives of order `j ≤ k` vanish at infinity, and

`‖D^j u(x)‖ ≤ C ‖u‖_{H^s}` for all `x` and `j ≤ k`.

In particular, for `2s > n`, convergence in `H^s` implies uniform convergence of the continuous
representatives.

A tempered distribution lying in `H^s` for every real `s` is therefore a smooth function. These
whole-space statements hold for every real order and with values in a complex Hilbert space; for
integer orders on an open set, without bounds, see `TauCeti.Wkp.exists_contDiffOn_ae_eq`. For the
weak-derivative space `W^{k,2}(ℝⁿ)` with `2k > n` the continuous representative depends linearly
and boundedly on the function, so that

`sup_x |u(x)| ≤ C ‖u‖_{W^{k,2}}`.

For a `Cᵏ` function `f` with square-integrable derivatives through order `k` this reads
`sup_x |f(x)| ≤ C ∑_{i ≤ k} ‖Dⁱ f‖₂`.

## The Fourier argument

For a tempered distribution `u` in the Bessel-potential space `H^s`, `2s > n`, Mathlib's
`TemperedDistribution.MemSobolev.fourier_memL1` shows that its Fourier transform is an `L¹`
function `v`: Cauchy–Schwarz pairs `(1 + |ξ|²)^{s/2} 𝓕u ∈ L²` with `(1 + |ξ|²)^{-s/2} ∈ L²`. Fourier
inversion on `𝓢'` gives `u = 𝓕⁻ v`, and for `v ∈ L¹` the distribution `𝓕⁻ v` is the function
`x ↦ ∫ e^{2πi⟪ξ, x⟫} v(ξ) dξ` (`MeasureTheory.Lp.fourierInv_toTemperedDistribution_apply`). This
function is continuous by dominated convergence and vanishes at infinity by the Riemann–Lebesgue
lemma, and it represents `u` almost everywhere because both have the same pairings with Schwartz
functions (`MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq`). Quantitatively,
`|𝓕⁻ v (x)| ≤ ‖v‖₁`, and by Plancherel the `H^s` norm of `u` is the `L²` norm of
`(1 + |ξ|²)^{s/2} v`, so Cauchy–Schwarz gives `‖v‖₁ ≤ ‖(1 + |ξ|²)^{-s/2}‖₂ ‖u‖_{H^s}`
(`TemperedDistribution.MemSobolev.eLpNorm_one_le_mul_enorm_toBesselPotentialSpace`,
`TauCeti.memLp_rpow_neg_one_add_norm_sq`).

For derivatives the same argument applies to the moments of `v`: Cauchy–Schwarz pairs
`(1 + |ξ|²)^{s/2} v ∈ L²` with `(1 + |ξ|²)^{-(s-j)/2} ∈ L²`, so `‖ξ‖ ^ j ‖v ξ‖` is integrable when
`2 (s - j) > n`. Mathlib's `Real.contDiff_fourier` and `Real.iteratedFDeriv_fourier` then make
`𝓕⁻ v` a `C^k` function whose `j`-th derivative is the Fourier transform of an integrable function,
bounded by `(2π) ^ j ∫ ‖ξ‖ ^ j ‖v ξ‖` and vanishing at infinity by the Riemann–Lebesgue lemma.

On the whole space the weak-derivative space `W^{k,2}` is the Bessel-potential space `H^{k,2}`
(`MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq`), so every `u ∈ W^{k,2}(ℝⁿ)` has a
representative in `C₀(ℝⁿ)`. Two continuous functions that agree almost everywhere are equal, so
the representative is unique and depends linearly on `u`. Its graph is closed, since convergence
in `W^{k,2}` gives almost-everywhere convergence along a subsequence and convergence in `C₀` is
uniform, so the closed graph theorem makes the map `u ↦ u` bounded from `W^{k,2}(ℝⁿ)` to `C₀(ℝⁿ)`.
This last step does not depend on `k` or `p`, and is `TauCeti.Wkp.toZeroAtInftyOfExists`.

The statements are for Lebesgue measure `volume`, the measure of Mathlib's Bessel-potential
spaces.

## Main declarations

* `TemperedDistribution.MemSobolev.exists_zeroAtInftyContinuousMap_ae_eq`: an `L²` function in
  `H^s`, `2s > n`, agrees almost everywhere with a continuous function vanishing at infinity.
* `MemSobolev.eLpNorm_one_add_norm_sq_rpow_smul_eq_enorm_toBesselPotentialSpace` (in
  `TemperedDistribution`): the `H^s` norm of a distribution whose Fourier transform is an `L¹`
  function `v` is the `L²` norm of `(1 + ‖ξ‖ ^ 2) ^ (s / 2) v`.
* `TemperedDistribution.MemSobolev.eLpNorm_one_le_mul_enorm_toBesselPotentialSpace`: the bound
  `‖v‖₁ ≤ ‖(1 + ‖ξ‖ ^ 2) ^ (-s / 2)‖₂ ‖f‖_{H^s}` for that `v`.
* `TemperedDistribution.exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace`: the bound
  `|u(x)| ≤ C ‖u‖_{H^s}`, `2s > n`, almost everywhere.
* `TemperedDistribution.ae_tendsto_of_tendsto_toBesselPotentialSpace`: convergence in `H^s`,
  `2s > n`, implies convergence almost everywhere.
* `TemperedDistribution.exists_toBesselPotentialSpace_eq_tsum_and_ae_tendsto`: a series of `L²`
  functions in `H^s`, `2s > n`, converging in `H^s` converges almost everywhere to an `L²`
  function whose `H^s` element is its sum.
* `TemperedDistribution.tendsto_cocompact_of_mem_realSobolevFunctions`: a continuous real
  function in `H^s`, `2s > n`, tends to zero at infinity.
* `TemperedDistribution.MemSobolev.exists_contDiff_ae_eq`: an `L²` function in `H^s`,
  `2s > n + 2k`, agrees almost everywhere with a `C^k` function.
* `TemperedDistribution.exists_contDiff_ae_eq_of_mem_realSobolevFunctions`: the version for real
  functions; `TemperedDistribution.exists_contDiff_ae_eq_of_forall_mem_realSobolevFunctions` gives
  a smooth representative of a real function lying in every `H^k`.
* `TemperedDistribution.contDiff_of_mem_realSobolevFunctions`,
  `TemperedDistribution.exists_norm_iteratedFDeriv_le_of_mem_realSobolevFunctions`: a continuous
  real function in `H^s`, `2s > n + 2k`, is `C^k` with bounded derivatives of order at most `k`.
* `TemperedDistribution.MemSobolev.integrable_norm_pow_mul_norm`,
  `TemperedDistribution.MemSobolev.integral_norm_pow_mul_norm_le`: the moments
  `∫ ‖ξ‖ ^ j ‖v ξ‖ ≤ ‖(1 + ‖ξ‖ ^ 2) ^ (-(s - j) / 2)‖₂ ‖f‖_{H^s}` of `v = 𝓕 f`, `2 (s - j) > n`.
* `TemperedDistribution.MemSobolev.contDiff_of_ae_eq`: a continuous representative of an `L²`
  function in `H^s`, `s > k + n / 2`, is `C^k`.
* `TemperedDistribution.MemSobolev.tendsto_iteratedFDeriv_cocompact_of_ae_eq`: its derivatives
  of order `j`, `s > j + n / 2`, vanish at infinity.
* `TemperedDistribution.exists_norm_iteratedFDeriv_le_mul_norm_toBesselPotentialSpace`: the bound
  `‖D^j u(x)‖ ≤ C ‖u‖_{H^s}` for `j ≤ k`, `s > k + n / 2`.
* `TemperedDistribution.tendstoUniformly_of_tendsto_toBesselPotentialSpace`: convergence in
  `H^s`, `2s > n`, implies uniform convergence of the continuous representatives.
* `TemperedDistribution.contDiff_of_forall_memSobolev_of_ae_eq`,
  `TemperedDistribution.exists_contDiff_eq_integral_of_forall_memSobolev`: functions and tempered
  distributions lying in every `H^s` are smooth.
* `TauCeti.Wkp.toZeroAtInfty`: the Sobolev embedding `W^{k,2}(ℝⁿ) →L[ℝ] C₀(ℝⁿ)` for `2k > n`.
* `TauCeti.Wkp.value_ae_eq_toZeroAtInfty`, `TauCeti.Wkp.toZeroAtInfty_eq_iff`: the embedding sends
  a Sobolev function to its unique continuous representative.
* `TauCeti.Wkp.toZeroAtInfty_injective`: the continuous representative determines the Sobolev
  function.
* `TauCeti.exists_norm_le_mul_sum_lpNorm_iteratedFDeriv`: the bound
  `sup_x |f(x)| ≤ C ∑_{i ≤ k} ‖Dⁱ f‖₂` for `Cᵏ` functions `f` with square-integrable derivatives
  through order `k`, `2k > n`.

## References

* G. B. Folland, *Real Analysis*, 2nd ed., §9.3 (the Sobolev embeddings `H_s ⊆ C₀` for
  `s > n / 2` and `H_s ⊆ C^k` for `s > k + n / 2`, proved by showing that the Fourier transform,
  weighted by `|ξ|^j` for `j ≤ k`, is integrable).
* M. Taylor, *Partial Differential Equations I*, Chapter 4, §1.
-/

public section

noncomputable section

open MeasureTheory Filter Module Topology TopologicalSpace
open scoped FourierTransform SchwartzMap ZeroAtInfty ENNReal Real

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

namespace TemperedDistribution

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Sobolev embedding into `C₀`.** An `L²` function on `E` lying in the Bessel-potential space
`H^s` with `s > dim E / 2` agrees almost everywhere with a continuous function vanishing at
infinity. -/
theorem MemSobolev.exists_zeroAtInftyContinuousMap_ae_eq {s : ℝ} (hs : finrank ℝ E < 2 * s)
    {u : Lp F 2 (volume : Measure E)} (hu : MemSobolev s 2 (u : 𝓢'(E, F))) :
    ∃ g : C₀(E, F), u =ᵐ[volume] g := by
  obtain ⟨v, hv⟩ := hu.fourier_memL1 hs
  have hint : Integrable (fun x => (v : E → F) (-x)) :=
    (L1.integrable_coeFn v).comp_neg
  -- The inverse Fourier transform of `v` is the Fourier transform of `x ↦ v (-x)`.
  have hneg : 𝓕⁻ (v : E → F) = 𝓕 (fun x => (v : E → F) (-x)) :=
    Real.fourierInv_eq_fourier_comp_neg _
  let g : C₀(E, F) :=
    { toFun := 𝓕⁻ (v : E → F)
      continuous_toFun := hneg ▸ VectorFourier.fourierIntegral_continuous
        Real.continuous_fourierChar
        (by simpa only [innerₗ_apply_apply] using continuous_inner) hint
      zero_at_infty' := hneg ▸ tendsto_integral_exp_inner_smul_cocompact _ }
  -- Fourier inversion on `𝓢'` identifies `u` with `𝓕⁻ v`.
  refine ⟨g, ?_⟩
  rw [ZeroAtInftyContinuousMap.coe_mk]
  exact Lp.ae_eq_fourierInv_of_fourier_eq hv

/-- **The `H^s` norm on the Fourier side.** If the Fourier transform of `f ∈ H^s` is an `L¹`
function `v`, then `‖f‖_{H^s}` is the `L²` norm of `(1 + ‖ξ‖ ^ 2) ^ (s / 2) v`. -/
theorem MemSobolev.eLpNorm_one_add_norm_sq_rpow_smul_eq_enorm_toBesselPotentialSpace {s : ℝ}
    {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f) {v : Lp F 1 (volume : Measure E)} (hv : 𝓕 f = v) :
    eLpNorm (fun ξ => (1 + ‖ξ‖ ^ 2) ^ (s / 2) • v ξ) 2 volume =
      ‖hf.toBesselPotentialSpace‖ₑ := by
  -- The `L²` function `𝓕 (J^s f)` represents the weight times `v`.
  have hae : ((𝓕 hf.toBesselPotentialSpace.toLp : Lp F 2 (volume : Measure E)) : E → F) =ᵐ[volume]
      fun ξ => (1 + ‖ξ‖ ^ 2) ^ (s / 2) • v ξ :=
    (BesselPotentialSpace.fourier_toLp_ae_eq hf.toBesselPotentialSpace (v := v)
      (by rwa [MemSobolev.toBesselPotentialSpace_toDistr])).mono fun ξ h =>
        h.trans (Complex.coe_smul _ _)
  rw [eLpNorm_congr_ae hae.symm, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm,
    BesselPotentialSpace.norm_fourier_toLp_eq]

/-! ### Derivatives: the embedding `H^s ⊆ C^k` for `s > k + n / 2` -/

/-- Both moment statements at once: `‖ξ‖ ^ j ‖v ξ‖` is dominated by the integrable function
`(1 + ‖ξ‖ ^ 2) ^ (j / 2) ‖v ξ‖`, whose integral Cauchy–Schwarz bounds. -/
private theorem MemSobolev.integrable_norm_pow_mul_norm_and_integral_le {s : ℝ} {j : ℕ}
    (hs : finrank ℝ E < 2 * (s - j)) {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f)
    {v : Lp F 1 (volume : Measure E)} (hv : 𝓕 f = v) :
    Integrable (fun ξ : E => ‖ξ‖ ^ j * ‖v ξ‖) ∧
      ∫ ξ, ‖ξ‖ ^ j * ‖v ξ‖ ≤
        (eLpNorm (fun ξ : E => (1 + ‖ξ‖ ^ 2) ^ (-(s - j) / 2)) 2 volume).toReal *
          ‖hf.toBesselPotentialSpace‖ := by
  set K := eLpNorm (fun ξ : E => (1 + ‖ξ‖ ^ 2) ^ (-(s - j) / 2)) 2 volume
  have hK : K ≠ ∞ := (TauCeti.memLp_rpow_neg_one_add_norm_sq volume hs).eLpNorm_lt_top.ne
  -- The weighted function `w = (1 + ‖ξ‖ ^ 2) ^ (j / 2) v` dominates `‖ξ‖ ^ j ‖v ξ‖`.
  set w : E → F := fun ξ => (1 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) • v ξ
  have hwc : Continuous fun ξ : E => (1 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) :=
    (by fun_prop : Continuous fun ξ : E => 1 + ‖ξ‖ ^ 2).rpow_const fun ξ =>
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'
  have hvm : AEStronglyMeasurable (v : E → F) := (L1.integrable_coeFn v).aestronglyMeasurable
  have hwm : AEStronglyMeasurable w := hwc.aestronglyMeasurable.smul hvm
  have hw : eLpNorm w 1 volume ≤ K * ‖hf.toBesselPotentialSpace‖ₑ := by
    have h :=
      TauCeti.eLpNorm_one_le_eLpNorm_rpow_neg_one_add_norm_sq_mul_eLpNorm_one_add_norm_sq_rpow_smul
        (volume : Measure E) (s - j) w
    have heq : (fun ξ : E => (1 + ‖ξ‖ ^ 2) ^ ((s - j) / 2) • w ξ) =
        fun ξ => (1 + ‖ξ‖ ^ 2) ^ (s / 2) • v ξ := by
      funext ξ
      simp only [w, smul_smul, ← TauCeti.one_add_norm_sq_rpow_add]
      congr 2
      ring
    rwa [heq, hf.eLpNorm_one_add_norm_sq_rpow_smul_eq_enorm_toBesselPotentialSpace hv] at h
  have hlt : eLpNorm w 1 volume < ∞ :=
    hw.trans_lt (ENNReal.mul_lt_top hK.lt_top eNorm_lt_top)
  have hwi : Integrable w :=
    memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 hlt)
  have hle (ξ : E) : ‖ξ‖ ^ j * ‖v ξ‖ ≤ ‖w ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    calc ‖ξ‖ ^ j = (‖ξ‖ ^ (2 : ℝ)) ^ ((j : ℝ) / 2) := by
          rw [← Real.rpow_mul (norm_nonneg ξ), show (2 : ℝ) * ((j : ℝ) / 2) = j by ring,
            Real.rpow_natCast]
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) := by
          rw [Real.rpow_two]
          gcongr
          linarith
  have hint : Integrable (fun ξ : E => ‖ξ‖ ^ j * ‖v ξ‖) :=
    hwi.norm.mono' ((continuous_norm.pow j).aestronglyMeasurable.mul hvm.norm)
      (.of_forall fun ξ => (Real.norm_of_nonneg (by positivity)).trans_le (hle ξ))
  refine ⟨hint, ?_⟩
  calc ∫ ξ, ‖ξ‖ ^ j * ‖v ξ‖ ≤ ∫ ξ, ‖w ξ‖ := integral_mono hint hwi.norm hle
    _ ≤ K.toReal * ‖hf.toBesselPotentialSpace‖ := by
      rw [integral_norm_eq_lintegral_eNorm hwm]
      rw [eLpNorm_one_eq_lintegral_eNorm hwm, ← ofReal_norm, ← ENNReal.ofReal_toReal hK,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hw
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hw

/-- **Moments of the Fourier transform of a Sobolev function.** If the Fourier transform of
`f ∈ H^s` is an `L¹` function `v` and `2 (s - j) > dim E`, then `‖ξ‖ ^ j ‖v ξ‖` is integrable. -/
theorem MemSobolev.integrable_norm_pow_mul_norm {s : ℝ} {j : ℕ}
    (hs : finrank ℝ E < 2 * (s - j)) {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f)
    {v : Lp F 1 (volume : Measure E)} (hv : 𝓕 f = v) :
    Integrable (fun ξ : E => ‖ξ‖ ^ j * ‖v ξ‖) :=
  (hf.integrable_norm_pow_mul_norm_and_integral_le hs hv).1

/-- **The moment bound.** If the Fourier transform of `f ∈ H^s` is an `L¹` function `v` and
`2 (s - j) > dim E`, then `∫ ‖ξ‖ ^ j ‖v ξ‖ ≤ ‖(1 + ‖ξ‖ ^ 2) ^ (-(s - j) / 2)‖₂ ‖f‖_{H^s}`, by
Cauchy–Schwarz. For `j = 0` this is
`TemperedDistribution.MemSobolev.eLpNorm_one_le_mul_enorm_toBesselPotentialSpace`. -/
theorem MemSobolev.integral_norm_pow_mul_norm_le {s : ℝ} {j : ℕ}
    (hs : finrank ℝ E < 2 * (s - j)) {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f)
    {v : Lp F 1 (volume : Measure E)} (hv : 𝓕 f = v) :
    ∫ ξ, ‖ξ‖ ^ j * ‖v ξ‖ ≤
      (eLpNorm (fun ξ : E => (1 + ‖ξ‖ ^ 2) ^ (-(s - j) / 2)) 2 volume).toReal *
        ‖hf.toBesselPotentialSpace‖ :=
  (hf.integrable_norm_pow_mul_norm_and_integral_le hs hv).2

/-- The moments of `ξ ↦ v (-ξ)`, the function whose Fourier transform is `𝓕⁻ v`, are those of
`v`. -/
private theorem MemSobolev.integrable_norm_pow_mul_norm_neg {s : ℝ} {j : ℕ}
    (hs : finrank ℝ E < 2 * (s - j)) {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f)
    {v : Lp F 1 (volume : Measure E)} (hv : 𝓕 f = v) :
    Integrable (fun ξ : E => ‖ξ‖ ^ j * ‖(v : E → F) (-ξ)‖) := by
  simpa only [norm_neg] using (hf.integrable_norm_pow_mul_norm hs hv).comp_neg

/-- If the Fourier transform of `f ∈ H^s` is an `L¹` function `v`, then `𝓕⁻ v` is `C^k` when
`2 (s - k) > dim E`. -/
private theorem MemSobolev.contDiff_fourierInv {s : ℝ} {k : ℕ}
    (hs : finrank ℝ E < 2 * (s - k)) {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f)
    {v : Lp F 1 (volume : Measure E)} (hv : 𝓕 f = v) :
    ContDiff ℝ k (𝓕⁻ (v : E → F)) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  refine Real.contDiff_fourier (N := k) fun j hj => hf.integrable_norm_pow_mul_norm_neg ?_ hv
  have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
  linarith

open VectorFourier in
/-- The `j`-th derivative of `𝓕⁻ v` is the Fourier transform of
`ξ ↦ (-2πi ⟪ξ, ·⟫) ^ j v (-ξ)`. -/
private theorem MemSobolev.iteratedFDeriv_fourierInv {s : ℝ} {j : ℕ}
    (hs : finrank ℝ E < 2 * (s - j)) {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f)
    {v : Lp F 1 (volume : Measure E)} (hv : 𝓕 f = v) :
    iteratedFDeriv ℝ j (𝓕⁻ (v : E → F)) =
      𝓕 (fun ξ => fourierPowSMulRight (innerSL ℝ) (fun ξ => (v : E → F) (-ξ)) ξ j) := by
  have hvm : AEStronglyMeasurable (fun ξ => (v : E → F) (-ξ)) :=
    (L1.integrable_coeFn v).comp_neg.aestronglyMeasurable
  have hint (i : ℕ) (hi : (i : ℕ∞) ≤ j) :
      Integrable (fun ξ : E => ‖ξ‖ ^ i * ‖(v : E → F) (-ξ)‖) := by
    refine hf.integrable_norm_pow_mul_norm_neg ?_ hv
    have hi' : (i : ℝ) ≤ j := by exact_mod_cast hi
    linarith
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact Real.iteratedFDeriv_fourier (N := j) hint hvm le_rfl

/-- The bound `‖D^j (𝓕⁻ v) x‖ ≤ (2π) ^ j ‖(1 + ‖ξ‖ ^ 2) ^ (-(s - j) / 2)‖₂ ‖f‖_{H^s}`. -/
private theorem MemSobolev.norm_iteratedFDeriv_fourierInv_le {s : ℝ} {j : ℕ}
    (hs : finrank ℝ E < 2 * (s - j)) {f : 𝓢'(E, F)} (hf : MemSobolev s 2 f)
    {v : Lp F 1 (volume : Measure E)} (hv : 𝓕 f = v) (x : E) :
    ‖iteratedFDeriv ℝ j (𝓕⁻ (v : E → F)) x‖ ≤
      (2 * π) ^ j * (eLpNorm (fun ξ : E => (1 + ‖ξ‖ ^ 2) ^ (-(s - j) / 2)) 2 volume).toReal *
        ‖hf.toBesselPotentialSpace‖ := by
  rw [hf.iteratedFDeriv_fourierInv hs hv]
  refine (Real.norm_fourier_le_integral_norm _ x).trans ?_
  calc ∫ ξ, ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) (fun ξ => (v : E → F) (-ξ)) ξ j‖
      ≤ ∫ ξ, (2 * π) ^ j * (‖ξ‖ ^ j * ‖(v : E → F) (-ξ)‖) := by
        refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
          ((hf.integrable_norm_pow_mul_norm_neg hs hv).const_mul _) (.of_forall fun ξ => ?_)
        refine (VectorFourier.norm_fourierPowSMulRight_le _ _ ξ j).trans ?_
        have hL : 2 * π * ‖innerSL ℝ (E := E)‖ ≤ 2 * π := by
          simpa using mul_le_mul_of_nonneg_left (norm_innerSL_le (E := E) ℝ)
            (by positivity : (0 : ℝ) ≤ 2 * π)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hL j) (by positivity)
    _ = (2 * π) ^ j * ∫ ξ, ‖ξ‖ ^ j * ‖(v : E → F) ξ‖ := by
        rw [integral_const_mul]
        congr 1
        simpa only [norm_neg] using integral_neg_eq_self (fun ξ : E => ‖ξ‖ ^ j * ‖(v : E → F) ξ‖)
          volume
    _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        exact hf.integral_norm_pow_mul_norm_le hs hv

/-- **Sobolev embedding into `C^k`.** A continuous representative `g` of an `L²` function in the
Bessel-potential space `H^s` with `s > k + dim E / 2` is `k` times continuously differentiable.
Such a representative exists by `MemSobolev.exists_zeroAtInftyContinuousMap_ae_eq`. -/
theorem MemSobolev.contDiff_of_ae_eq {s : ℝ} {k : ℕ} (hs : finrank ℝ E < 2 * (s - k))
    {u : Lp F 2 (volume : Measure E)} (hu : MemSobolev s 2 (u : 𝓢'(E, F))) {g : E → F}
    (hg : Continuous g) (hug : u =ᵐ[volume] g) : ContDiff ℝ k g := by
  obtain ⟨v, hv⟩ := hu.fourier_memL1 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  rw [Lp.eq_fourierInv_of_ae_eq hv hg hug]
  exact hu.contDiff_fourierInv hs hv

/-- **The quantitative Sobolev embedding `H^s ⊆ C^k`, `s > k + n / 2`.** There is a constant `C`,
depending only on `s`, `k` and `E`, such that every continuous representative `g` of an `L²`
function `u ∈ H^s` satisfies `‖D^j g(x)‖ ≤ C ‖u‖_{H^s}` for all `j ≤ k` and all `x`. -/
theorem exists_norm_iteratedFDeriv_le_mul_norm_toBesselPotentialSpace {s : ℝ} {k : ℕ}
    (hs : finrank ℝ E < 2 * (s - k)) :
    ∃ C, 0 ≤ C ∧ ∀ {u : Lp F 2 (volume : Measure E)} (hu : MemSobolev s 2 (u : 𝓢'(E, F)))
      {g : E → F}, Continuous g → u =ᵐ[volume] g →
        ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C * ‖hu.toBesselPotentialSpace‖ := by
  set c : ℕ → ℝ := fun j =>
    (2 * π) ^ j * (eLpNorm (fun ξ : E => (1 + ‖ξ‖ ^ 2) ^ (-(s - j) / 2)) 2 volume).toReal
  have hc (j : ℕ) : 0 ≤ c j := by positivity
  refine ⟨∑ j ∈ Finset.range (k + 1), c j, Finset.sum_nonneg fun j _ => hc j,
    fun {u} hu {g} hg hug j hj x => ?_⟩
  have hsj : (finrank ℝ E : ℝ) < 2 * (s - j) := by
    have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
    linarith
  obtain ⟨v, hv⟩ := hu.fourier_memL1 (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  rw [Lp.eq_fourierInv_of_ae_eq hv hg hug]
  refine (hu.norm_iteratedFDeriv_fourierInv_le hsj hv x).trans ?_
  gcongr
  exact Finset.single_le_sum (fun i _ => hc i) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

open scoped ContDiff in
/-- **Sobolev functions of every order are smooth.** A continuous representative of an `L²`
function lying in `H^s` for every real `s` is smooth. -/
theorem contDiff_of_forall_memSobolev_of_ae_eq {u : Lp F 2 (volume : Measure E)}
    (hu : ∀ s, MemSobolev s 2 (u : 𝓢'(E, F))) {g : E → F} (hg : Continuous g)
    (hug : u =ᵐ[volume] g) : ContDiff ℝ ∞ g :=
  contDiff_infty.2 fun k => (hu (k + finrank ℝ E / 2 + 1)).contDiff_of_ae_eq (by linarith) hg hug

open scoped ContDiff in
/-- **Tempered distributions in every `H^s` are smooth functions.** A tempered distribution lying
in the Bessel-potential space `H^s` for every real `s` is given by a smooth function `g`: it pairs
with every Schwartz function `φ` as `∫ φ • g`. -/
theorem exists_contDiff_eq_integral_of_forall_memSobolev {f : 𝓢'(E, F)}
    (hf : ∀ s, MemSobolev s 2 f) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ φ : 𝓢(E, ℂ), f φ = ∫ x, φ x • g x := by
  obtain ⟨u, rfl⟩ := memSobolev_zero_iff.1 (hf 0)
  obtain ⟨g, hg⟩ := (hf (finrank ℝ E / 2 + 1)).exists_zeroAtInftyContinuousMap_ae_eq (by linarith)
  refine ⟨g, contDiff_of_forall_memSobolev_of_ae_eq hf g.continuous hg, fun φ => ?_⟩
  rw [Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (hg.mono fun x hx => by simp only [hx])

end TemperedDistribution

namespace TauCeti

namespace Wkp

variable {k : ℕ}

end Wkp

end TauCeti
