/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Sobolev/BesselPotential/Schwartz.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Schwartz functions in the Bessel-potential spaces

Let `E` be a finite-dimensional real inner product space. Every Schwartz function `u` lies in
Mathlib's Bessel-potential space `H^{s,p}(E, F)` (`SchwartzMap.memSobolev`), with `Lᵖ` part the
Schwartz function `J^s u = 𝓕⁻ (⟨ξ⟩ ^ s 𝓕 u)`, where `⟨ξ⟩ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2)`. This file
packages this inclusion as a continuous linear map and proves that its range is dense for
`p < ∞`, since `J^s` is a bijection of Schwartz space and Schwartz functions are dense in `Lᵖ`.
Operators that are first defined and estimated on Schwartz functions, such as
pseudodifferential operators, therefore extend uniquely to bounded operators on `H^{s,p}`.

For `p = 2` and values in a complex Hilbert space `F`, the norm is computed on the Fourier side by
Plancherel's theorem: the `H^s` norm of `u` is the `L²` norm of `⟨ξ⟩ ^ s 𝓕 u`, and more generally
an element of `H^s` whose weighted Fourier transform `⟨ξ⟩ ^ s 𝓕 u` is represented by `G ∈ L²`
has norm `‖G‖`. Changing the order `s` of the space that carries a tempered distribution
multiplies the `L²` Fourier transform of its `L²` part by the corresponding weight. The weighted
Fourier transform of a Schwartz function lies in every `L^q` for any normed complex `F`.

## Main declarations

* `SchwartzMap.toBesselPotentialSpaceCLM`: the inclusion `𝓢(E, F) →L[ℂ] H^{s,p}(E, F)`.
* `SchwartzMap.toBesselPotentialSpaceCLM_injective`: this inclusion is injective, so a nonzero
  Schwartz function has positive `H^{s,p}` norm (`SchwartzMap.norm_toBesselPotentialSpaceCLM_pos`).
* `SchwartzMap.denseRange_toBesselPotentialSpaceCLM`: its range is dense for `p < ∞`.
* `SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero`,
  `BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply`: the identification `H^{0,p} = Lᵖ`.
* `SchwartzMap.norm_toBesselPotentialSpaceCLM_zero`: on `H^{0,p}` the inclusion is isometric for
  the `Lᵖ` norm.
* `SchwartzMap.norm_toBesselPotentialSpaceCLM_of_subsingleton`: on a point every `H^{s,p}` norm
  of `u` is `‖u 0‖` times a power of the measure of the point.
* `SchwartzMap.eLpNorm_le_of_toBesselPotentialSpaceCLM_eq`: the `Lᵖ` bound of an operator on
  `H^{0,p}` that sends one Schwartz function to another.
* `BesselPotentialSpace.continuousLinearMap_ext`: continuous linear maps out of `H^{s,p}`,
  `p < ∞`, are determined by their values on Schwartz functions, and
  `BesselPotentialSpace.continuousLinearMap_ext_real` for complex-linear maps out of
  `H^{s,p}(E, ℂ)` on real Schwartz functions.
* `BesselPotentialSpace.continuousLinearMap_eq_integral`: hence an operator out of `H^{s,p}`,
  `p < ∞`, is the Bochner integral of an integrable family of operators once their pairings with
  Schwartz functions agree on Schwartz inputs.
* `BesselPotentialSpace.toTemperedDistribution_fourier_toLp`,
  `BesselPotentialSpace.fourier_toLp_eq_of_smulLeftCLM_fourier_eq`: for Hilbert-space values, the
  `L²` Fourier transform of the `L²` part of `u ∈ H^s` is the weighted Fourier transform
  `⟨ξ⟩ ^ s 𝓕 u`; `SchwartzMap.fourier_toLp_toBesselPotentialSpaceCLM` computes it for a Schwartz
  function.
* `BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq`: for Hilbert-space values, the `H^s`
  norm is the `L²` norm of the weighted Fourier transform.
* `BesselPotentialSpace.fourier_toLp_ae_eq_of_toDistr_eq`: elements of `H^s` and `H^t` with the
  same tempered distribution have `L²` Fourier transforms differing by the weight `⟨ξ⟩ ^ (t - s)`,
  and `BesselPotentialSpace.memLp_smul_fourier_toLp_of_toDistr_eq`: the weighted Fourier transform
  `⟨ξ⟩ ^ (s - t) 𝓕 v.toLp` of `v ∈ H^t` is square integrable when `v` lies in `H^s`.
* `BesselPotentialSpace.fourier_toLp_ae_eq`: for `h ∈ H^{s,2}` whose tempered distribution has the
  Fourier transform `v ∈ L^q`, the `L²` Fourier transform of `J^s h` is `(1 + ‖ξ‖²)^{s/2} v`.
* `BesselPotentialSpace.norm_sq_eq_norm_sq_add_mul_sum_norm_sq`: Plancherel's identity
  `‖h‖²_{H^{1,2}} = ‖h‖²_{L²} + (2π)⁻² ∑ᵢ ‖∂ᵢh‖²_{L²}` along an orthonormal basis.
* `SchwartzMap.norm_toBesselPotentialSpaceCLM`: for Hilbert-space values, the `H^s` norm of a
  Schwartz function `u` is the `L²` norm of `⟨ξ⟩ ^ s 𝓕 u`.
* `SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier`: `⟨ξ⟩ ^ s 𝓕 u` lies in every `L^q`,
  `q ≠ 0`.
* `SchwartzMap.norm_toBesselPotentialSpaceCLM_sq`: the square of the `H^s` norm of a Schwartz
  function is `∫ ⟨ξ⟩ ^ (2s) ‖𝓕 u ξ‖²`.
* `SchwartzMap.norm_toBesselPotentialSpaceCLM_add_one_sq`: raising the order by one adds the
  derivatives, `‖u‖²_{H^{s+1}} = ‖u‖²_{H^s} + (2π)⁻² ∑ᵢ ‖∂_{bᵢ} u‖²_{H^s}`; in particular
  (`SchwartzMap.norm_toBesselPotentialSpaceCLM_one_sq`)
  `‖u‖²_{H¹} = ∫ ‖u‖² + (2π)⁻² ∑ᵢ ∫ ‖∂_{bᵢ} u‖²`.
* `SchwartzMap.norm_toBesselPotentialSpaceCLM_compSubConstCLM`: translation preserves the
  `H^{s,p}` norm of a Schwartz function.
* `SchwartzMap.norm_toBesselPotentialSpaceCLM_cutoffExponential_one_le`: the `H^s` norm of the
  wave packet `y ↦ exp(i ⟪y, ξ⟫) φ(y) v` is at most `2 ^ (|s| / 2) ⟨ξ / 2π⟩ ^ s ‖φ‖_{H^{|s|}} ‖v‖`,
  and
  `SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_cutoffExponential_smul_le`: hence the `H^s`
  norms of the wave packets of frequency `t ξ` are `O(t ^ s)` as `t → ∞`.
* `SchwartzMap.inv_two_pi_sq_mul_integral_norm_lineDerivOp_sq_le`: the `H¹` norm of a Schwartz
  function bounds the `L²` norm of each of its first derivatives.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed., Wiley, 1999,
  §9.3.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap BesselPotentialSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An order `s` above half the dimension of `E` is nonnegative, so that `H^{s,p}(E, F)` embeds
in `Lᵖ` (`BesselPotentialSpace.inclusionLp`). -/
theorem TauCeti.nonneg_of_finrank_lt_two_mul {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) :
    0 ≤ s := by
  linarith [(Module.finrank ℝ E).cast_nonneg (α := ℝ)]

namespace SchwartzMap

/-- The inclusion of Schwartz functions into the Bessel-potential space `H^{s,p}`, as a continuous
linear map. It sends `u` to the element of `H^{s,p}` whose underlying tempered distribution is `u`
(`SchwartzMap.toDistr_toBesselPotentialSpaceCLM`); its `Lᵖ` part is the Schwartz function
`J^s u`, the Fourier multiplier with symbol `⟨ξ⟩ ^ s` applied to `u`. -/
def toBesselPotentialSpaceCLM (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    𝓢(E, F) →L[ℂ] H^{s, p}(E, F) :=
  ((BesselPotentialSpace.toLpₗᵢ E F s p).symm.toContinuousLinearEquiv :
      Lp F p (volume : Measure E) →L[ℂ] H^{s, p}(E, F)) ∘L
    toLpCLM ℂ F p volume ∘L
      fourierMultiplierCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))

variable {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

@[simp]
theorem toLp_toBesselPotentialSpaceCLM (u : 𝓢(E, F)) :
    (toBesselPotentialSpaceCLM s p u).toLp =
      (fourierMultiplierCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) u).toLp p := by
  rw [← BesselPotentialSpace.toLpₗᵢ_apply, toBesselPotentialSpaceCLM]
  simp

/-- The `Lᵖ` part of a Schwartz function `u` in `H^{s,p}` is almost everywhere the Schwartz function
`J^s u`. -/
theorem coeFn_toLp_toBesselPotentialSpaceCLM (u : 𝓢(E, F)) :
    (toBesselPotentialSpaceCLM s p u).toLp =ᵐ[volume]
      fourierMultiplierCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) u := by
  rw [toLp_toBesselPotentialSpaceCLM]
  exact coeFn_toLp _ (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' volume

/-- The `H^{s,p}` norm of a Schwartz function `u` is the `Lᵖ` norm of the Schwartz function
`J^s u`. -/
theorem norm_toBesselPotentialSpaceCLM_eq_eLpNorm (u : 𝓢(E, F)) :
    ‖toBesselPotentialSpaceCLM s p u‖ =
      (eLpNorm (fourierMultiplierCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) u) p
        volume).toReal := by
  rw [← BesselPotentialSpace.norm_toLp_eq, toLp_toBesselPotentialSpaceCLM, norm_toLp]

@[simp]
theorem toDistr_toBesselPotentialSpaceCLM (u : 𝓢(E, F)) :
    (toBesselPotentialSpaceCLM s p u).toDistr = (u : 𝓢'(E, F)) := by
  simp only [toBesselPotentialSpaceCLM, ContinuousLinearMap.comp_apply, toLpCLM_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    BesselPotentialSpace.toLpₗᵢ_symm_apply, Lp.toTemperedDistribution_toLp_eq,
    ← besselPotential_toTemperedDistributionCLM_eq, besselPotential_besselPotential_apply,
    add_neg_cancel, besselPotential_zero, ContinuousLinearMap.id_apply]

/-- The inclusion of Schwartz functions into `H^{s,p}` is injective. -/
theorem toBesselPotentialSpaceCLM_injective (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (toBesselPotentialSpaceCLM (E := E) (F := F) s p) := by
  intro u v h
  have hd := congrArg BesselPotentialSpace.toDistr h
  simp only [toDistr_toBesselPotentialSpaceCLM,
    ← Lp.toTemperedDistribution_toLp_eq (p := p)] at hd
  exact injective_toLp (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' volume
    (LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot hd)

/-- In `H^{0,p} = Lᵖ` the `Lᵖ` part of a Schwartz function `u` is `u` itself. -/
theorem toLp_toBesselPotentialSpaceCLM_zero (u : 𝓢(E, F)) :
    (toBesselPotentialSpaceCLM 0 p u).toLp = u.toLp p := by
  simp [fourierMultiplierCLM_const]

/-- The `H^{0,p}` norm of a Schwartz function is its `Lᵖ` norm. -/
theorem norm_toBesselPotentialSpaceCLM_zero (u : 𝓢(E, F)) :
    ‖toBesselPotentialSpaceCLM 0 p u‖ = (eLpNorm u p volume).toReal := by
  rw [← BesselPotentialSpace.norm_toLp_eq, toLp_toBesselPotentialSpaceCLM_zero, norm_toLp]

/-- **Schwartz functions are dense in `H^{s,p}`** for `p < ∞`. -/
theorem denseRange_toBesselPotentialSpaceCLM (s : ℝ) (hp : p ≠ ∞) :
    DenseRange (toBesselPotentialSpaceCLM (E := E) (F := F) s p) := by
  have hsurj : Function.Surjective
      (fourierMultiplierCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))) :=
    fun ψ ↦ ⟨_, fourierMultiplierCLM_one_add_norm_sq_rpow_fourierMultiplierCLM_neg s ψ⟩
  exact (BesselPotentialSpace.toLpₗᵢ E F s p).symm.surjective.denseRange.comp
    ((denseRange_toLpCLM (F := F) hp).comp hsurj.denseRange (toLpCLM ℝ F p volume).continuous)
    (BesselPotentialSpace.toLpₗᵢ E F s p).symm.continuous

omit [CompleteSpace F] in
/-- The weighted Fourier transform `⟨ξ⟩ ^ s 𝓕 u` of a Schwartz function is a Schwartz function,
so it lies in every `L^q`. When `F` is a complex Hilbert space, its `L²` norm is the `H^s` norm of
`u` (`SchwartzMap.norm_toBesselPotentialSpaceCLM`). -/
theorem memLp_one_add_norm_sq_rpow_smul_fourier (s : ℝ) (u : 𝓢(E, F)) (q : ℝ≥0∞) (hq : q ≠ 0) :
    MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ) q volume := by
  have hw : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  exact ((smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u)).memLp q
    hq volume).ae_eq (.of_forall fun ξ ↦ smulLeftCLM_apply_apply hw _ ξ)

/-- The `L²` Fourier transform of the `L²` part of a Schwartz function `u` in `H^s` is the weighted
Fourier transform `⟨ξ⟩ ^ s 𝓕 u`. -/
theorem fourier_toLp_toBesselPotentialSpaceCLM {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (s : ℝ) (u : 𝓢(E, F)) :
    𝓕 (toBesselPotentialSpaceCLM s 2 u).toLp =
      (smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u)).toLp 2 := by
  rw [toLp_toBesselPotentialSpaceCLM, toLp_fourier_eq, fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq]

/-- The `H^s` norm of a Schwartz function `u` is the `L²` norm of `⟨ξ⟩ ^ s 𝓕 u`. -/
theorem norm_toBesselPotentialSpaceCLM {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (s : ℝ) (u : 𝓢(E, F)) :
    ‖toBesselPotentialSpaceCLM s 2 u‖ =
      (eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume).toReal := by
  rw [← BesselPotentialSpace.norm_toLp_eq, toLp_toBesselPotentialSpaceCLM,
    norm_toLp_fourierMultiplierCLM_eq (by fun_prop)]

end SchwartzMap

namespace BesselPotentialSpace

/-- Continuous linear maps out of `H^{s,p}`, `p < ∞`, into a Hausdorff space are determined by
their values on Schwartz functions. -/
theorem continuousLinearMap_ext {G : Type*} [AddCommMonoid G] [Module ℂ G] [TopologicalSpace G]
    [T2Space G] {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T T' : H^{s, p}(E, F) →L[ℂ] G}
    (h : ∀ u : 𝓢(E, F), T (SchwartzMap.toBesselPotentialSpaceCLM s p u) =
      T' (SchwartzMap.toBesselPotentialSpaceCLM s p u)) :
    T = T' :=
  ContinuousLinearMap.ext fun f ↦ congrFun
    ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM s hp).equalizer T.continuous T'.continuous
      (funext h)) f

section Fourier

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {s : ℝ}

/-- The `L²` Fourier transform of the `L²` part of `u ∈ H^s` is the weighted Fourier transform
`⟨ξ⟩ ^ s 𝓕 u` of the tempered distribution `u`. -/
theorem toTemperedDistribution_fourier_toLp (u : H^{s}(E, F)) :
    ((𝓕 u.toLp : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
      smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u.toDistr) := by
  rw [← Lp.fourier_toTemperedDistribution_eq, ← u.bessel_toDistr_eq_toLp,
    fourier_besselPotential_eq_smulLeftCLM_fourier_apply]

/-- **The Fourier transform of the Bessel potential.** If `h ∈ H^{s,2}` has a tempered distribution
whose Fourier transform is an `L^q` function `v`, for any `1 ≤ q ≤ ∞`, then the Fourier transform of
the `L²` function `J^s h` is `(1 + ‖ξ‖²)^{s/2} v(ξ)` almost everywhere. -/
theorem fourier_toLp_ae_eq (h : H^{s}(E, F)) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {v : Lp F q (volume : Measure E)} (hv : 𝓕 h.toDistr = v) :
    𝓕 h.toLp =ᵐ[volume] fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • v ξ := by
  rw [← Lp.toTemperedDistribution_eq_smulLeftCLM_iff (by fun_prop),
    toTemperedDistribution_fourier_toLp, hv]

/-- If the weighted Fourier transform `⟨ξ⟩ ^ s 𝓕 u` of `u ∈ H^s` is the tempered distribution of
`G ∈ L²`, then `G` is the `L²` Fourier transform of the `L²` part of `u`. -/
theorem fourier_toLp_eq_of_smulLeftCLM_fourier_eq {u : H^{s}(E, F)}
    {G : Lp F 2 (volume : Measure E)}
    (h : smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u.toDistr) = G) :
    𝓕 u.toLp = G :=
  LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := F)
    (μ := (volume : Measure E)) (p := 2)) (by
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
      rw [toTemperedDistribution_fourier_toLp, h])

/-- The `H^s` norm is the `L²` norm of the weighted Fourier transform: if `⟨ξ⟩ ^ s 𝓕 u` is the
tempered distribution of `G ∈ L²`, then `‖u‖ = ‖G‖`. -/
theorem norm_eq_of_smulLeftCLM_fourier_eq {u : H^{s}(E, F)} {G : Lp F 2 (volume : Measure E)}
    (h : smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u.toDistr) = G) :
    ‖u‖ = ‖G‖ := by
  rw [← norm_fourier_toLp_eq, fourier_toLp_eq_of_smulLeftCLM_fourier_eq h]

end Fourier

end BesselPotentialSpace
