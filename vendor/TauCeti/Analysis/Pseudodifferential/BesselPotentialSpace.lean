/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/BesselPotentialSpace.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Uniform.Sharp
public import TauCeti.Analysis.Pseudodifferential.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Symbol.Map
public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology
public import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Analysis.Sobolev.BesselPotential.Extension
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Regularization
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Pseudodifferential operators with compact spatial support on `H^{s,p}`

Let `a` be a symbol of order `m` on `ℝⁿ` (`TauCeti.Symbol n V W m`) that vanishes for positions
outside a compact set, with values in operators between finite-dimensional complex normed spaces
`V` and `W`, and let `1 < p < ∞`. Its left quantization `Op(a)` extends from Schwartz functions to
a bounded operator `H^{s,p}(ℝⁿ; V) → H^{s - m,p}(ℝⁿ; W)` between Mathlib's Bessel-potential spaces,
for every real `s`. This file defines this extension for every symbol whose estimates are uniform
in the position (`TauCeti.Symbol.quantizeUniformBesselPotentialSpace`) and proves that it extends
`Op(a)` for symbols with compact spatial support; for complex Hilbert fibres and uniform symbols
this is proved in `TauCeti/Analysis/Pseudodifferential/Lp/BesselPotentialSpace.lean`. This is the
`Lᵖ` form of the Sobolev mapping theorem `TauCeti.Symbol.exists_quantizeSobolev` for `p = 2`; it is
the estimate behind the `Lᵖ` versions of local elliptic regularity
(`TauCeti.Symbol.memSobolev_smulLeftCLM_of_memSobolev_quantizeUniformBesselPotentialSpace`).

## The argument

Plancherel's theorem, which gives the case `p = 2`, is not available for `p ≠ 2`; the
Mihlin–Hörmander multiplier theorem replaces it. Composition with a frequency multiplier on the
right is exact in the left quantization, so `Op(a) J^{-s} = Op(b)` for the symbol
`b = a ⟨ξ⟩^(-s)` of order `t = m - s` with compact spatial support, where `J^r` is the Bessel
potential. Composition on the left is given by the composition symbol `TauCeti.Symbol.sharp`, so
the estimate to prove is the `Lᵖ` bound for `Op(⟨ξ⟩^(-t) # b) = J^{-t} Op(b)`.

Expanding `b` in its Fourier transform `b̂(η, ξ)` in the position writes this operator as a
superposition of modulated Fourier multipliers,

`Op(⟨ξ⟩^(-t) # b) w (x) = ∫ exp(2πi ⟪η, x⟫) 𝓕⁻ (N_η 𝓕 w) (x) dη`, with
`N_η(ζ) = ⟨ζ + η⟩ ^ (-t) b̂(η, 2πζ)`.

The rapid decay of `b̂` in `η`, its symbol estimates in the frequency
(`TauCeti.Symbol.HasCompactSpatialSupport.exists_norm_iteratedFDeriv_fourier_slice_le`) and
Peetre's inequality give Mihlin's condition `‖D^k N_η(ζ)‖ ≤ A_η / ‖ζ‖ ^ k` with
`A_η = C ⟨η⟩ ^ (-(n + 1))` integrable in `η`. The operator-valued Mihlin–Hörmander theorem
(`TauCeti.exists_eLpNorm_fourierInv_apply_le_of_norm_iteratedFDeriv_le`) bounds each multiplier
by `C A_η` on `Lᵖ`, and Minkowski's integral inequality
(`TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top`) sums these bounds over `η`.

Every constant in this argument is linear in the bounds on the Fourier slices of `b`, and those are
controlled by continuous seminorms of `a` uniformly over the symbols vanishing outside a fixed
compact set (`TauCeti.Symbol.exists_norm_iteratedFDeriv_fourier_slice_le_seminorm`). So the
operator norm of `Op(a) : H^{s,p} → H^{s - m,p}` is at most a continuous seminorm of `a` on such
symbols (`TauCeti.Symbol.exists_norm_quantizeUniformBesselPotentialSpace_le_seminorm`), and a
continuous family of them has quantizations that depend continuously on the parameter in the
operator norm
(`TauCeti.Symbol.continuous_quantizeUniformBesselPotentialSpace`). Unlike the case `p = 2`
(`TauCeti.Symbol.exists_norm_quantizeSobolev_le_sum_seminorm`), the seminorm involves frequency
derivatives of `a` of order up to `n + 1`, through Mihlin's condition.

## Main declarations

All in the namespace `TauCeti.Symbol`:

* `quantizeUniformBesselPotentialSpace`: the bounded operator `H^{s,p} → H^{s - m,p}`, which for
  symbols with compact spatial support extends `Op(a)` from Schwartz functions
  (`HasCompactSpatialSupport.quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM`).
  For `p = 2`, complex Hilbert spaces as fibres and compact spatial support it is
  `quantizeSobolev` (`HasCompactSpatialSupport.quantizeUniformBesselPotentialSpace_two`).
* `HasBesselPotentialSpaceExtension`: the property that the operator extends `Op(a)` from Schwartz
  functions for every `s`. For `p < ∞` it is closed under the linear operations on symbols, under
  raising the order, and under `uniformSharp` (`HasBesselPotentialSpaceExtension.add`,
  `HasBesselPotentialSpaceExtension.uniformSharp`, and the lemmas after them). The linearity of the
  operator in the symbol, its compatibility with the inclusions, with composition
  (`HasBesselPotentialSpaceExtension.quantizeUniformBesselPotentialSpace_uniformSharp`,
  `HasBesselPotentialSpaceExtension.toDistr_quantizeUniformBesselPotentialSpace_uniformSharp`), and
  across exponents
  (`HasBesselPotentialSpaceExtension.toDistr_quantizeUniformBesselPotentialSpace_congr_exponent`),
  and the multiplication operators of symbols `f(x)`
  (`HasBesselPotentialSpaceExtension.toDistr_quantizeUniformBesselPotentialSpace_ofSpatial`) are
  proved once from this property
  (`HasBesselPotentialSpaceExtension.quantizeUniformBesselPotentialSpace_add` and the lemmas after
  it), through the density lemma
  `HasBesselPotentialSpaceExtension.toDistr_quantizeUniformBesselPotentialSpace_eq_of_forall`, and
  specialized to symbols with compact spatial support
  (`HasCompactSpatialSupport.hasBesselPotentialSpaceExtension`).
* `IsUniformlySmoothing.exists_toDistr_quantizeUniformBesselPotentialSpace_eq_of_forall`,
  `IsUniformlySmoothing.memSobolev_toDistr_quantizeUniformBesselPotentialSpace_of_forall`: if
  uniform symbols have the `H^{·,p}` extension property (`p < ∞`), uniformly smoothing symbols gain
  every order of `H^{·,p}` regularity.
* `hasBesselPotentialSpaceExtension_const`, `quantizeUniformBesselPotentialSpace_const`,
  `hasBesselPotentialSpaceExtension_besselPotential`,
  `quantizeUniformBesselPotentialSpace_besselPotential`,
  `toDistr_quantizeUniformBesselPotentialSpace_besselPotential`: for `p < ∞`, constant symbols and
  Bessel-potential symbols have the extension property over arbitrary complete complex normed
  fibres, quantizing to `BesselPotentialSpace.postcomp` and the canonical isometric isomorphism
  `H^{s,p} → H^{s - m,p}` (`TemperedDistribution.besselPotential` on tempered distributions).
* `exists_norm_quantizeUniformBesselPotentialSpace_le_seminorm`: for symbols vanishing outside a
  fixed compact set, the operator norm is at most a continuous seminorm of the symbol.
* `continuous_quantizeUniformBesselPotentialSpace`: continuity of `Op(a)` in the operator norm
  along a continuous family of such symbols.
* `quantizeUniformBesselPotentialSpace_map`: for `1 < p < ∞` and compact spatial support, the
  symbol `L ∘ a ∘ K` quantizes to `L ∘ Op(a) ∘ K` for constant fibre maps `L` and `K`, the
  `H^{s,p}` form of `quantizeSobolev_map`.
* `HasCompactSpatialSupport.quantizeUniformBesselPotentialSpace_sub`: the operator takes
  differences of symbols to differences of operators.
* `HasCompactSpatialSupport.toDistr_quantizeUniformBesselPotentialSpace_congr`: the operators for
  different orders `s` and for symbols with the same coefficient agree as maps of tempered
  distributions;
  `HasCompactSpatialSupport.toDistr_quantizeUniformBesselPotentialSpace_congr_exponent` is the same
  for different exponents `p` and `q`, through the Sobolev embedding `H^{s,p} ⊆ H^{s - δ,q}` for
  `p < q`.
* `HasCompactSpatialSupport.toDistr_quantizeUniformBesselPotentialSpace_smulLeft`: the symbol
  `ψ(x) a(x, ξ)` quantizes to `ψ Op(a)`.
* `toDistr_quantizeUniformBesselPotentialSpace_ofSpatial_smul_id`: the symbol `φ(x)` quantizes to
  multiplication by `φ`.
* `toDistr_quantizeUniformBesselPotentialSpace_sharp`: `Op(a # b) = Op(a) ∘ Op(b)`.
* `toDistr_apply_apply_eq_add_of_comp_eq_id_add`: the parametrix identity
  `Op(b) Op(a) = 1 + Op(r)` passes from Schwartz space to bounded extensions of these operators on
  Bessel-potential spaces, as an identity of tempered distributions.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (3.31)
  (the Fourier transform in the position of a symbol with compact spatial support, used there
  for `p = 2`).
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Theorem 6.2.7 (Mihlin–Hörmander).
* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed.,
  Theorem 6.19 (Minkowski's integral inequality).
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform SchwartzMap
open scoped ContDiff RealInnerProductSpace SchwartzMap ENNReal NNReal BesselPotentialSpace

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {t : ℝ} {b : Symbol n V W t}

/-- The multiplier `ζ ↦ ⟨ζ + η⟩ ^ (-t) b̂(η, 2πζ)`. -/
private def shiftedMultiplier (b : Symbol n V W t) (η ζ : CoordinateSpace n) :
    V →L[ℂ] W :=
  (1 + ‖ζ + η‖ ^ 2) ^ (-t / 2) • 𝓕 (fun y ↦ b.coefficient (y, (2 * π) • ζ)) η

/-- The weight `ζ ↦ ⟨ζ + η⟩ ^ (-t)` of the shifted multiplier is smooth. -/
private theorem contDiff_shiftedWeight (t : ℝ) (η : CoordinateSpace n) :
    ContDiff ℝ ∞ fun ζ : CoordinateSpace n ↦ (1 + ‖ζ + η‖ ^ 2) ^ (-t / 2) :=
  (Function.hasTemperateGrowth_one_add_norm_sq_rpow (CoordinateSpace n) _).1.comp
    (contDiff_id.add contDiff_const)

private theorem HasCompactSpatialSupport.contDiff_shiftedMultiplier
    (hb : b.HasCompactSpatialSupport) (η : CoordinateSpace n) :
    ContDiff ℝ ∞ (shiftedMultiplier b η) :=
  (contDiff_shiftedWeight t η).smul (hb.contDiff_fourier_slice_smul η)

/-- The constants of a family of nonnegative per-order bounds combine into one bound: their sum
over `Finset.range N` is nonnegative and dominates each of its terms. -/
private theorem sum_range_nonneg_and_le {B : ℕ → ℝ} (hB0 : ∀ j, 0 ≤ B j) (N : ℕ) :
    0 ≤ ∑ j ∈ Finset.range N, B j ∧ ∀ j < N, B j ≤ ∑ i ∈ Finset.range N, B i :=
  ⟨Finset.sum_nonneg fun j _ ↦ hB0 j,
    fun _ hj ↦ Finset.single_le_sum (fun i _ ↦ hB0 i) (Finset.mem_range.2 hj)⟩

/-- **Mihlin bounds of the shifted multiplier.** There is a constant `M`, depending only on `n`,
`t`, `k` and `r`, with the following property. If the derivatives of order at most `k` of
`ξ ↦ b̂(η, ξ)` are bounded by `B ⟨ξ⟩ ^ (t - j) ⟨η⟩ ^ (-(r + |t| + k))`, then
`‖D^k N_η(ζ)‖ ≤ M B ⟨ζ⟩ ^ (-k) ⟨η⟩ ^ (-r)`. -/
private theorem exists_norm_iteratedFDeriv_shiftedMultiplier_le_mul (k : ℕ) (r : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ b : Symbol n V W t, b.HasCompactSpatialSupport → ∀ B, 0 ≤ B →
      (∀ j ≤ k, ∀ η ξ : CoordinateSpace n,
        ‖iteratedFDeriv ℝ j (fun ξ ↦ 𝓕 (fun y ↦ b.coefficient (y, ξ)) η) ξ‖ ≤
          B * (1 + ‖ξ‖ ^ 2) ^ ((t - j) / 2) * (1 + ‖η‖ ^ 2) ^ (-(r + |-t| + k) / 2)) →
      ∀ η ζ : CoordinateSpace n, ‖iteratedFDeriv ℝ k (shiftedMultiplier b η) ζ‖ ≤
        M * B * (1 + ‖ζ‖ ^ 2) ^ (-(k : ℝ) / 2) * (1 + ‖η‖ ^ 2) ^ (-r / 2) := by
  choose A hA0 hA using fun i : ℕ ↦ exists_norm_iteratedFDeriv_one_add_norm_add_sq_rpow_le
    (E := CoordinateSpace n) (-t) i
  -- The factor by which rescaling the frequency by `2π` changes the bound of order `j`.
  set E : ℕ → ℝ := fun j ↦ (2 * π) ^ j * (2 * π) ^ |t - j|
  have hE0 (j : ℕ) : 0 ≤ E j := by positivity
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i * E (k - i),
    Finset.sum_nonneg fun i _ ↦ by have := hA0 i; have := hE0 (k - i); positivity,
    fun b hb B hB0 hB η ζ ↦ ?_⟩
  refine (norm_iteratedFDeriv_smul_le (contDiff_shiftedWeight t η)
    (hb.contDiff_fourier_slice_smul η) ζ (mod_cast le_top)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hη : 1 ≤ 1 + ‖η‖ ^ 2 := by nlinarith [sq_nonneg ‖η‖]
  have hA0 := hA0 i
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun ζ ↦ (1 + ‖ζ + η‖ ^ 2) ^ (-t / 2)) ζ‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun ζ ↦ 𝓕 (fun y ↦ b.coefficient (y, (2 * π) • ζ)) η) ζ‖
      ≤ (k.choose i : ℝ) *
          (A i * (1 + ‖ζ‖ ^ 2) ^ ((-t - i) / 2) * (1 + ‖η‖ ^ 2) ^ ((|-t| + i) / 2)) *
          (E (k - i) * B * (1 + ‖ζ‖ ^ 2) ^ ((t - ↑(k - i)) / 2) *
            (1 + ‖η‖ ^ 2) ^ (-(r + |-t| + k) / 2)) := by
        gcongr
        exacts [hA i ζ η, hb.norm_iteratedFDeriv_fourier_slice_smul_le hB0
          (hB (k - i) (Nat.sub_le k i)) η ζ]
    _ = (k.choose i : ℝ) * A i * E (k - i) * B *
          ((1 + ‖ζ‖ ^ 2) ^ ((-t - i) / 2) * (1 + ‖ζ‖ ^ 2) ^ ((t - ↑(k - i)) / 2)) *
          ((1 + ‖η‖ ^ 2) ^ ((|-t| + i) / 2) * (1 + ‖η‖ ^ 2) ^ (-(r + |-t| + k) / 2)) := by ring
    _ = (k.choose i : ℝ) * A i * E (k - i) * B * (1 + ‖ζ‖ ^ 2) ^ (-(k : ℝ) / 2) *
          (1 + ‖η‖ ^ 2) ^ ((i - k - r) / 2) := by
        rw [← one_add_norm_sq_rpow_add, ← one_add_norm_sq_rpow_add, Nat.cast_sub hik]
        congr 2 <;> ring_nf
    _ ≤ (k.choose i : ℝ) * A i * E (k - i) * B * (1 + ‖ζ‖ ^ 2) ^ (-(k : ℝ) / 2) *
          (1 + ‖η‖ ^ 2) ^ (-r / 2) := by
        gcongr
        have : (i : ℝ) ≤ k := mod_cast hik
        linarith

/-- **Mihlin bounds of the shifted multiplier.** `‖D^k N_η(ζ)‖ ≤ C ⟨ζ⟩ ^ (-k) ⟨η⟩ ^ (-r)`, for
every `k` and `r`. -/
private theorem HasCompactSpatialSupport.exists_norm_iteratedFDeriv_shiftedMultiplier_le
    (hb : b.HasCompactSpatialSupport) (k : ℕ) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ η ζ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ k (shiftedMultiplier b η) ζ‖ ≤
        C * (1 + ‖ζ‖ ^ 2) ^ (-(k : ℝ) / 2) * (1 + ‖η‖ ^ 2) ^ (-r / 2) := by
  obtain ⟨M, hM0, hM⟩ :=
    exists_norm_iteratedFDeriv_shiftedMultiplier_le_mul (V := V) (W := W) (n := n) (t := t) k r
  choose B hB0 hB using fun j : ℕ ↦
    hb.exists_norm_iteratedFDeriv_fourier_slice_le j (r + |-t| + k)
  obtain ⟨hS0, hS⟩ := sum_range_nonneg_and_le hB0 (k + 1)
  refine ⟨M * ∑ j ∈ Finset.range (k + 1), B j, mul_nonneg hM0 hS0,
    hM b hb _ hS0 fun j hj η ξ ↦ (hB j η ξ).trans ?_⟩
  gcongr
  exact hS j (by omega)

/-- The shifted multiplier is bounded by `C ⟨η⟩ ^ (-r)`, uniformly in `ζ`. -/
private theorem HasCompactSpatialSupport.exists_norm_shiftedMultiplier_le
    (hb : b.HasCompactSpatialSupport) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ η ζ : CoordinateSpace n,
      ‖shiftedMultiplier b η ζ‖ ≤ C * (1 + ‖η‖ ^ 2) ^ (-r / 2) := by
  obtain ⟨C, hC0, hC⟩ := hb.exists_norm_iteratedFDeriv_shiftedMultiplier_le 0 r
  exact ⟨C, hC0, fun η ζ ↦ by simpa using hC η ζ⟩

private theorem HasCompactSpatialSupport.continuous_shiftedMultiplier
    (hb : b.HasCompactSpatialSupport) :
    Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦ shiftedMultiplier b q.2 q.1 := by
  have h := hb.continuous_fourier_slice.comp
    ((continuous_snd).prodMk (continuous_const_smul (2 * π) |>.comp continuous_fst))
  have hw : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦
      (1 + ‖q.1 + q.2‖ ^ 2) ^ (-t / 2) :=
    (by fun_prop : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦
      1 + ‖q.1 + q.2‖ ^ 2).rpow_const fun _ ↦ Or.inl (by positivity)
  exact hw.smul h

/-- The composition symbol of the Bessel weight of order `-t` with `b`, at the angular frequency
`2πζ`, is the superposition `∫ exp(2πi ⟪η, x⟫) N_η(ζ) dη`. -/
private theorem coefficient_besselPotential_sharp (hb : b.HasCompactSpatialSupport)
    (x ζ : CoordinateSpace n) :
    ((besselPotential (-t) : Symbol n W W (-t)).sharp b hb).coefficient (x, (2 * π) • ζ) =
      ∫ η, (𝐞 ⟪η, x⟫ : ℂ) • shiftedMultiplier b η ζ := by
  rw [coefficient_sharp]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  have h : (2 * π)⁻¹ • ((2 * π) • ζ + (2 * π) • η) = ζ + η := by
    rw [← smul_add, inv_smul_smul₀ (by positivity)]
  simp only [coefficient_besselPotential, h, shiftedMultiplier]
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, Complex.coe_smul]

/-- **The superposition formula.** The quantization of the composition symbol of the Bessel
weight of order `-t` with `b` is a superposition of modulated Fourier multipliers:
`Op(⟨ξ⟩^(-t) # b) w (x) = ∫ exp(2πi ⟪η, x⟫) 𝓕⁻ (N_η 𝓕 w) (x) dη`. -/
private theorem quantizeSchwartzValue_besselPotential_sharp_eq_integral
    (hb : b.HasCompactSpatialSupport) (w : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue ((besselPotential (-t) : Symbol n W W (-t)).sharp b hb).coefficient w x =
      ∫ η, (𝐞 ⟪η, x⟫ : ℂ) • 𝓕⁻ (fun ζ ↦ shiftedMultiplier b η ζ (𝓕 w ζ)) x := by
  obtain ⟨C, -, hC⟩ := hb.exists_norm_shiftedMultiplier_le ((n : ℝ) + 1)
  exact quantizeSchwartzValue_eq_integral_smul_fourierInv (C := C) (M := 0)
    (hb.continuous_shiftedMultiplier.comp continuous_swap)
    integrable_one_add_norm_sq_rpow_neg_succ_div_two (fun η ζ ↦ (hC η ζ).trans_eq (by simp))
    (coefficient_besselPotential_sharp hb x) w

/-- In dimension `0` every quantization is bounded on `Lᵖ`: positions and frequencies range over
a single point of mass `μ`, so `Op(a) w = μ a(0, 0) (w 0)` up to that mass, and
`‖Op(a) w‖_p ≤ μ ‖a(0, 0)‖ μ ‖w‖_p`. -/
private theorem eLpNorm_quantizeSchwartzValue_le_of_dim_zero {m : ℝ} (a : Symbol 0 V W m)
    (p : ℝ≥0∞) (w : 𝓢(CoordinateSpace 0, V)) :
    eLpNorm (quantizeSchwartzValue a.coefficient w) p volume ≤
      ENNReal.ofReal ((volume : Measure (CoordinateSpace 0)).real Set.univ *
        (‖a.coefficient (0, 0)‖ * (volume : Measure (CoordinateSpace 0)).real Set.univ)) *
        eLpNorm w p volume := by
  set μ : ℝ := (volume : Measure (CoordinateSpace 0)).real Set.univ
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (a.contDiff_quantizeSchwartzValue w).continuous.aestronglyMeasurable
    (.of_forall fun x ↦ ?_) p
  rw [quantizeSchwartzValue_def]
  refine (norm_integral_le_of_norm_le_const (C := ‖a.coefficient (0, 0)‖ * (μ * ‖w x‖))
    (.of_forall fun ζ ↦ ?_)).trans (le_of_eq (by ring))
  rw [Circle.norm_smul, Subsingleton.elim (x, (2 * π) • ζ) (0, 0)]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  gcongr
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  refine (norm_integral_le_of_norm_le_const (C := ‖w x‖) (.of_forall fun y ↦ ?_)).trans
    (le_of_eq (by ring))
  rw [Circle.norm_smul, Subsingleton.elim y x]

/-- In dimension `0`, the value at the single point of the composition symbol of the Bessel
weight of order `-t` with `b` is at most `μ B`, where `μ` is the mass of the point and `B` bounds
the Fourier transform `b̂` of the position slice. -/
private theorem norm_coefficient_besselPotential_sharp_le_of_dim_zero {b : Symbol 0 V W t}
    (hb : b.HasCompactSpatialSupport) {B : ℝ}
    (hB : ‖𝓕 (fun y ↦ b.coefficient (y, 0)) 0‖ ≤ B) :
    ‖((besselPotential (-t) : Symbol 0 W W (-t)).sharp b hb).coefficient (0, 0)‖ ≤
      B * (volume : Measure (CoordinateSpace 0)).real Set.univ := by
  have h := coefficient_besselPotential_sharp hb 0 0
  rw [smul_zero] at h
  rw [h]
  refine norm_integral_le_of_norm_le_const (.of_forall fun η ↦ ?_)
  rw [norm_smul, Circle.norm_coe, one_mul, Subsingleton.elim η 0, shiftedMultiplier, smul_zero,
    zero_add, norm_zero]
  simpa using hB

/-- The modulated multipliers `(η, x) ↦ 𝓕⁻ (N_η 𝓕 w) (x)` of the superposition formula are jointly
continuous, by dominated convergence. -/
private theorem HasCompactSpatialSupport.continuous_fourierInv_shiftedMultiplier
    (hb : b.HasCompactSpatialSupport) (w : 𝓢(CoordinateSpace n, V)) :
    Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦
      𝓕⁻ (fun ζ ↦ shiftedMultiplier b q.2 ζ (𝓕 w ζ)) q.1 := by
  obtain ⟨C', -, hC'⟩ := hb.exists_norm_shiftedMultiplier_le 0
  simp only [Real.fourierInv_eq]
  refine continuous_of_dominated (bound := fun ζ ↦ C' * ‖𝓕 w ζ‖) (fun q ↦ ?_)
    (fun q ↦ .of_forall fun ζ ↦ ?_) ((𝓕 w).integrable.norm.const_mul C')
    (.of_forall fun ζ ↦ ?_)
  · exact (((Real.continuous_fourierChar.comp (by fun_prop)).smul
      ((hb.continuous_shiftedMultiplier.comp (continuous_id.prodMk continuous_const)).clm_apply
        (𝓕 w).continuous))).aestronglyMeasurable
  · rw [Circle.norm_smul]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    simpa using hC' q.2 ζ
  · exact (Real.continuous_fourierChar.comp (by fun_prop)).smul
      ((hb.continuous_shiftedMultiplier.comp (continuous_const.prodMk continuous_snd)).clm_apply
        continuous_const)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- **The Mihlin–Hörmander bound for each multiplier.** Let `1 < p < ∞` in positive dimension.
There is a constant `C₀`, depending only on `n`, `p`, `V` and `W`, such that if the multipliers
`N_η` satisfy Mihlin's condition `‖D^k N_η(ζ)‖ ≤ S ⟨ζ⟩ ^ (-k) ⟨η⟩ ^ (-(n + 1))` for `k ≤ n + 1`,
then `‖𝓕⁻ (N_η 𝓕 w)‖_p ≤ C₀ S ⟨η⟩ ^ (-(n + 1)) ‖w‖_p`. -/
private theorem exists_eLpNorm_fourierInv_shiftedMultiplier_le_mul [NeZero n] {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C₀ : ℝ≥0, ∀ (b : Symbol n V W t), b.HasCompactSpatialSupport → ∀ S : ℝ, 0 ≤ S →
      (∀ k ≤ n + 1, ∀ η ζ : CoordinateSpace n,
        ‖iteratedFDeriv ℝ k (shiftedMultiplier b η) ζ‖ ≤
          S * (1 + ‖ζ‖ ^ 2) ^ (-(k : ℝ) / 2) * (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)) →
      ∀ (η : CoordinateSpace n) (w : 𝓢(CoordinateSpace n, V)),
        eLpNorm (fun x ↦ 𝓕⁻ (fun ζ ↦ shiftedMultiplier b η ζ (𝓕 w ζ)) x) p volume ≤
          C₀ * ENNReal.ofReal (S * (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)) * eLpNorm w p volume := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_fourierInv_apply_le_of_norm_iteratedFDeriv_le
    (V := CoordinateSpace n) (G := V) (H := W) (N := n + 1) (by simp; omega) hp hp_top
  refine ⟨C₀, fun b hb S hS0 hS η w ↦ ?_⟩
  set ρ : ℝ := (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)
  have hρ0 : 0 ≤ ρ := by positivity
  choose D _ hD using fun k : ℕ ↦ hb.exists_norm_iteratedFDeriv_shiftedMultiplier_le k
    ((n : ℝ) + 1)
  have hA : ∀ k ≤ n + 1, ∀ ζ ≠ 0, ‖iteratedFDeriv ℝ k (shiftedMultiplier b η) ζ‖ ≤
      ((S * ρ).toNNReal : ℝ) / ‖ζ‖ ^ k := by
    intro k hk ζ hζ
    rw [Real.coe_toNNReal _ (mul_nonneg hS0 hρ0)]
    calc _ ≤ S * (1 + ‖ζ‖ ^ 2) ^ (-(k : ℝ) / 2) * ρ := hS k hk η ζ
      _ ≤ S * (‖ζ‖ ^ k)⁻¹ * ρ := by
          gcongr
          simpa [add_comm] using
            norm_sq_add_rpow_div_two_le zero_le_one (norm_ne_zero_iff.2 hζ)
              (neg_nonpos.2 (Nat.cast_nonneg k))
      _ = _ := by ring
  have hgrowth : (shiftedMultiplier b η).HasTemperateGrowth :=
    Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow (m := 0)
      (hb.contDiff_shiftedMultiplier η) fun k ↦ ⟨D k * ρ, fun ζ ↦ by
        rw [zero_sub, mul_right_comm]
        exact hD k η ζ⟩
  rw [← ENNReal.ofNNReal_toNNReal]
  exact hC₀ hgrowth hA w

/-- **The `Lᵖ` estimate in positive dimension.** Let `1 < p < ∞`. There is a constant `L`,
depending only on `n`, `p`, `V` and `W`, such that if the multipliers `N_η` satisfy Mihlin's
condition `‖D^k N_η(ζ)‖ ≤ S ⟨ζ⟩ ^ (-k) ⟨η⟩ ^ (-(n + 1))` for `k ≤ n + 1`, then the quantization
of the composition symbol `⟨ξ⟩ ^ (-t) # b` satisfies `‖Op(⟨ξ⟩ ^ (-t) # b) w‖_p ≤ L S ‖w‖_p` on
Schwartz functions: the superposition formula and Minkowski's integral inequality sum the bounds
for the single multipliers over `η`. -/
private theorem exists_eLpNorm_quantizeSchwartzValue_sharp_le_mul_of_shiftedMultiplier [NeZero n]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ L : ℝ≥0, ∀ (b : Symbol n V W t) (hb : b.HasCompactSpatialSupport) (S : ℝ), 0 ≤ S →
      (∀ k ≤ n + 1, ∀ η ζ : CoordinateSpace n,
        ‖iteratedFDeriv ℝ k (shiftedMultiplier b η) ζ‖ ≤
          S * (1 + ‖ζ‖ ^ 2) ^ (-(k : ℝ) / 2) * (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)) →
      ∀ w : 𝓢(CoordinateSpace n, V),
        eLpNorm (quantizeSchwartzValue
          ((besselPotential (-t) : Symbol n W W (-t)).sharp b hb).coefficient w) p volume ≤
          L * ENNReal.ofReal S * eLpNorm w p volume := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_fourierInv_shiftedMultiplier_le_mul (V := V) (W := W)
    (n := n) (t := t) hp hp_top
  set ρ : CoordinateSpace n → ℝ := fun η ↦ (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)
  set I : ℝ≥0∞ := ∫⁻ η, ENNReal.ofReal (ρ η)
  have hI : I ≠ (∞ : ℝ≥0∞) := integrable_one_add_norm_sq_rpow_neg_succ_div_two.lintegral_lt_top.ne
  refine ⟨C₀ * I.toNNReal, fun b hb S hS0 hS w ↦ ?_⟩
  obtain ⟨T, hTdef⟩ : ∃ T : CoordinateSpace n → CoordinateSpace n → W,
      T = fun η x ↦ 𝓕⁻ (fun ζ ↦ shiftedMultiplier b η ζ (𝓕 w ζ)) x := ⟨_, rfl⟩
  have hT (η : CoordinateSpace n) :
      eLpNorm (T η) p volume ≤ C₀ * ENNReal.ofReal (S * ρ η) * eLpNorm w p volume := by
    rw [hTdef]
    exact hC₀ b hb S hS0 hS η w
  have hcont : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦ T q.2 q.1 := by
    rw [hTdef]
    exact hb.continuous_fourierInv_shiftedMultiplier w
  have hsup : quantizeSchwartzValue
      ((besselPotential (-t) : Symbol n W W (-t)).sharp b hb).coefficient w =
        fun x ↦ ∫ η, (𝐞 ⟪η, x⟫ : ℂ) • T η x := by
    rw [hTdef]
    exact funext (quantizeSchwartzValue_besselPotential_sharp_eq_integral hb w)
  have he : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦ (𝐞 ⟪q.2, q.1⟫ : ℂ) :=
    Real.continuous_fourierChar_inner.comp continuous_swap
  have hF := he.smul hcont
  rw [hsup]
  calc eLpNorm (fun x ↦ ∫ η, (𝐞 ⟪η, x⟫ : ℂ) • T η x) p volume
      ≤ ∫⁻ η, eLpNorm (fun x ↦ (𝐞 ⟪η, x⟫ : ℂ) • T η x) p volume :=
        eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top
          (F := fun x η ↦ (𝐞 ⟪η, x⟫ : ℂ) • T η x) hF.aestronglyMeasurable hp.le hp_top
    _ = ∫⁻ η, eLpNorm (T η) p volume :=
        lintegral_congr fun η ↦ eLpNorm_congr_norm_ae
          (hF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
          (hcont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
          (.of_forall fun x ↦ by simp [norm_smul])
    _ ≤ ∫⁻ η, C₀ * ENNReal.ofReal (S * ρ η) * eLpNorm w p volume := lintegral_mono hT
    _ = C₀ * I * ENNReal.ofReal S * eLpNorm w p volume := by
        simp only [ENNReal.ofReal_mul hS0, ← mul_assoc]
        rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
          mul_right_comm (C₀ : ℝ≥0∞)]
    _ = _ := by
        rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hI]

/-- **The `Lᵖ` estimate.** Let `1 < p < ∞`. There is a constant `L`, depending only on `n`, `t`,
`p`, `V` and `W`, with the following property. If `b` is a symbol of order `t` with compact spatial
support and the derivatives of order at most `n + 1` of `ξ ↦ b̂(η, ξ)` are bounded by
`B ⟨ξ⟩ ^ (t - j) ⟨η⟩ ^ (-R)`, where `R = (n + 1) + |t| + (n + 1)`, then the quantization of the
composition symbol `⟨ξ⟩ ^ (-t) # b` satisfies `‖Op(⟨ξ⟩ ^ (-t) # b) w‖_p ≤ L B ‖w‖_p` on Schwartz
functions. -/
private theorem exists_eLpNorm_quantizeSchwartzValue_sharp_le_mul {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ L : ℝ≥0, ∀ (b : Symbol n V W t) (hb : b.HasCompactSpatialSupport) (B : ℝ), 0 ≤ B →
      (∀ j ≤ n + 1, ∀ η ξ : CoordinateSpace n,
        ‖iteratedFDeriv ℝ j (fun ξ ↦ 𝓕 (fun y ↦ b.coefficient (y, ξ)) η) ξ‖ ≤
          B * (1 + ‖ξ‖ ^ 2) ^ ((t - j) / 2) *
            (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 1 + |-t| + ((n + 1 : ℕ) : ℝ)) / 2)) →
      ∀ w : 𝓢(CoordinateSpace n, V),
        eLpNorm (quantizeSchwartzValue
          ((besselPotential (-t) : Symbol n W W (-t)).sharp b hb).coefficient w) p volume ≤
          L * ENNReal.ofReal B * eLpNorm w p volume := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · -- In dimension `0` the estimate is explicit.
    set μ : ℝ := (volume : Measure (CoordinateSpace 0)).real Set.univ
    refine ⟨(μ * (μ * μ)).toNNReal, fun b hb B _ hB w ↦ ?_⟩
    have hc := norm_coefficient_besselPotential_sharp_le_of_dim_zero hb
      (by simpa using hB 0 (Nat.zero_le _) 0 0)
    have hc' : μ * (‖((besselPotential (-t) : Symbol 0 W W (-t)).sharp b hb).coefficient
        (0, 0)‖ * μ) ≤ μ * (μ * μ) * B :=
      calc _ ≤ μ * (B * μ * μ) := by gcongr
        _ = _ := by ring
    refine (eLpNorm_quantizeSchwartzValue_le_of_dim_zero _ p w).trans ?_
    calc _ ≤ ENNReal.ofReal (μ * (μ * μ) * B) * eLpNorm w p volume := by
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofNNReal_toNNReal]
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨L, hL⟩ := exists_eLpNorm_quantizeSchwartzValue_sharp_le_mul_of_shiftedMultiplier
    (V := V) (W := W) (n := n) (t := t) hp hp_top
  choose M hM0 hM using fun k : ℕ ↦
    exists_norm_iteratedFDeriv_shiftedMultiplier_le_mul (V := V) (W := W) (n := n) (t := t) k
      ((n : ℝ) + 1)
  set M' : ℝ := ∑ k ∈ Finset.range (n + 2), M k
  obtain ⟨hM'0, hM'⟩ := sum_range_nonneg_and_le hM0 (n + 2)
  refine ⟨L * M'.toNNReal, fun b hb B hB0 hB w ↦ ?_⟩
  refine (hL b hb (M' * B) (mul_nonneg hM'0 hB0) (fun k hk η ζ ↦ ?_) w).trans_eq ?_
  · refine (hM k b hb B hB0 (fun j hj η ξ ↦ (hB j (hj.trans hk) η ξ).trans ?_) η ζ).trans ?_
    · have hη : 1 ≤ 1 + ‖η‖ ^ 2 := by nlinarith [sq_nonneg ‖η‖]
      have hk' : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hk
      gcongr
    · gcongr
      exact hM' k (by omega)
  · rw [ENNReal.ofReal_mul hM'0, ENNReal.coe_mul, ← mul_assoc, ENNReal.ofNNReal_toNNReal]

variable [CompleteSpace V] [CompleteSpace W]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- **From `Lᵖ` to `H^{s,p}`.** Let `b = a ⟨ξ⟩ ^ (-s)`, of order `m - s`. A constant `C` in the
`Lᵖ` estimate for `Op(⟨ξ⟩ ^ (s - m) # b)` on Schwartz functions bounds
`Op(a) : H^{s,p} → H^{s - m,p}` on Schwartz functions. -/
private theorem HasCompactSpatialSupport.norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le
    {m : ℝ} {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport) (s : ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}
    (hC : ∀ w : 𝓢(CoordinateSpace n, V),
      eLpNorm (quantizeSchwartzValue ((besselPotential (-(m + -s)) : Symbol n W W _).sharp
        (a.comp (besselPotential (-s))) (ha.comp_right _)).coefficient w) p volume ≤
        C * eLpNorm w p volume)
    (u : 𝓢(CoordinateSpace n, V)) :
    ‖toBesselPotentialSpaceCLM (s - m) p (quantizeUniformCLM a ha.isUniform u)‖ ≤
      C * ‖toBesselPotentialSpaceCLM s p u‖ := by
  -- Write `u = J^{-s} w` with `w = J^s u`, so that `Op(a) u = Op(b) w` for the symbol
  -- `b = a ⟨ξ⟩^(-s)` of order `m - s`, and `J^{s-m} Op(b) = Op(⟨ξ⟩^(s - m) # b)`.
  set b : Symbol n V W (m + -s) := a.comp (besselPotential (-s))
  have hb : b.HasCompactSpatialSupport := ha.comp_right _
  obtain ⟨w, hw⟩ : ∃ w : 𝓢(CoordinateSpace n, V), w = fourierMultiplierCLM V
      (fun x : CoordinateSpace n ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) u := ⟨_, rfl⟩
  have hu : fourierMultiplierCLM V
      (fun x : CoordinateSpace n ↦ (((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) w = u := by
    rw [hw]
    simpa using fourierMultiplierCLM_one_add_norm_sq_rpow_fourierMultiplierCLM_neg (-s) u
  have hg : (fun x : CoordinateSpace n ↦ (((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    TauCeti.hasTemperateGrowth_ofReal_one_add_norm_sq_rpow _
  have hbw : quantizeSchwartzValue b.coefficient w = quantizeSchwartzValue a.coefficient u := by
    funext y
    rw [← hu, quantizeSchwartzValue_fourierMultiplierCLM hg]
    congr 1
    funext q
    simp only [b, coefficient_comp, coefficient_besselPotential, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_id]
  have key : ⇑(fourierMultiplierCLM W
      (fun x : CoordinateSpace n ↦ (((1 + ‖x‖ ^ 2) ^ ((s - m) / 2) : ℝ) : ℂ))
        (quantizeUniformCLM a ha.isUniform u)) =
      quantizeSchwartzValue ((besselPotential (-(m + -s)) : Symbol n W W _).sharp b hb).coefficient
        w := by
    funext x
    rw [quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue, quantizeSchwartzValue_besselPotential]
    have hexp : (-(m + -s)) / 2 = (s - m) / 2 := by ring
    have hv : (hb.hasCompactSupport_quantizeSchwartzValue w).toSchwartzMap
        (b.contDiff_quantizeSchwartzValue w) = quantizeUniformCLM a ha.isUniform u := by
      ext y
      rw [HasCompactSupport.toSchwartzMap_toFun, hbw, quantizeUniformCLM_apply]
    rw [hexp, hv]
  rw [← BesselPotentialSpace.norm_toLp_eq, ← BesselPotentialSpace.norm_toLp_eq,
    toLp_toBesselPotentialSpaceCLM, toLp_toBesselPotentialSpaceCLM, norm_toLp, norm_toLp, key,
    ← ENNReal.coe_toReal C, ← ENNReal.toReal_mul]
  rw [← hw]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (w.memLp p (zero_lt_one.trans_le Fact.out).ne').eLpNorm_ne_top)
    (hC w)

/-- On Schwartz functions, `Op(a) : H^{s,p} → H^{s - m,p}` is bounded. -/
private theorem HasCompactSpatialSupport.exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le
    {m : ℝ} {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport) (s : ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ u : 𝓢(CoordinateSpace n, V),
      ‖toBesselPotentialSpaceCLM (s - m) p (quantizeUniformCLM a ha.isUniform u)‖ ≤
        C * ‖toBesselPotentialSpaceCLM s p u‖ := by
  have hb := ha.comp_right (besselPotential (-s) : Symbol n V V (-s))
  obtain ⟨L, hL⟩ := exists_eLpNorm_quantizeSchwartzValue_sharp_le_mul (V := V) (W := W) (n := n)
    (t := m + -s) hp hp_top
  choose B hB0 hB using fun j : ℕ ↦ hb.exists_norm_iteratedFDeriv_fourier_slice_le j
    ((n : ℝ) + 1 + |-(m + -s)| + ((n + 1 : ℕ) : ℝ))
  set B' : ℝ := ∑ j ∈ Finset.range (n + 2), B j
  obtain ⟨hB'0, hB'⟩ := sum_range_nonneg_and_le hB0 (n + 2)
  refine ⟨L * B'.toNNReal, ha.norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le s fun w ↦
    (hL _ hb B' hB'0 (fun j hj η ξ ↦ (hB j η ξ).trans ?_) w).trans_eq ?_⟩
  · gcongr
    exact hB' j (by omega)
  · rw [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal]

/-! ### The operator on `H^{s,p}` -/

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- **Pseudodifferential operators on `H^{s,p}`.** For a symbol `a` of order `m` whose estimates
are uniform in the position, the left quantization `Op(a)` as a bounded operator
`H^{s,p}(ℝⁿ; V) → H^{s - m,p}(ℝⁿ; W)`. Let `1 < p < ∞`. If `a` has compact spatial support and
`V` and `W` are finite-dimensional, or if `V` and `W` are complex Hilbert spaces, it extends
`Op(a)` from Schwartz functions: on a Schwartz function `u` it is the Schwartz function `Op(a) u`
(`HasCompactSpatialSupport.quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM` and
`quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM` in the namespace `TauCeti.Symbol`),
and by density of the Schwartz functions it is the unique continuous linear map with this property
(`BesselPotentialSpace.continuousLinearMap_ext`). Otherwise its value is unspecified. For `p = 2`,
complex Hilbert spaces `V` and `W` and compact spatial support it is
`TauCeti.Symbol.quantizeSobolev`
(`HasCompactSpatialSupport.quantizeUniformBesselPotentialSpace_two` in the namespace
`TauCeti.Symbol`). -/
def quantizeUniformBesselPotentialSpace {m : ℝ} (a : Symbol n V W m) (ha : a.IsUniform) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    H^{s, p}(CoordinateSpace n, V) →L[ℂ] H^{s - m, p}(CoordinateSpace n, W) :=
  ((toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := W) (s - m) p).comp
    (quantizeUniformCLM a ha)).toLinearMap.extendOfNorm
      (toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := V) s p).toLinearMap

section Operator

variable {m m' : ℝ} {a : Symbol n V W m} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- **The extension property from the `H^{s,p}` estimate.** Let `p < ∞`. If
`‖Op(a) u‖_{H^{s - m,p}} ≤ C ‖u‖_{H^{s,p}}` for every Schwartz function `u`, then on a Schwartz
function `u` the operator `Op(a) : H^{s,p} → H^{s - m,p}` is the Schwartz function `Op(a) u`. -/
theorem quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM_of_norm_le
    (ha : a.IsUniform) {s : ℝ} (hp_top : p ≠ (∞ : ℝ≥0∞)) {C : ℝ}
    (hC : ∀ u : 𝓢(CoordinateSpace n, V),
      ‖toBesselPotentialSpaceCLM (s - m) p (quantizeUniformCLM a ha u)‖ ≤
        C * ‖toBesselPotentialSpaceCLM s p u‖)
    (u : 𝓢(CoordinateSpace n, V)) :
    a.quantizeUniformBesselPotentialSpace ha s p (toBesselPotentialSpaceCLM s p u) =
      toBesselPotentialSpaceCLM (s - m) p (quantizeUniformCLM a ha u) := by
  rw [quantizeUniformBesselPotentialSpace,
    ← ContinuousLinearMap.coe_coe (toBesselPotentialSpaceCLM s p),
    LinearMap.extendOfNorm_eq (denseRange_toBesselPotentialSpaceCLM s hp_top)]
  · simp
  · exact ⟨C, by simpa using hC⟩

section Extension

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- **The extension property.** `a.HasBesselPotentialSpaceExtension ha p` states that for every
real `s` the operator `Op(a) : H^{s,p} → H^{s - m,p}` extends `Op(a)` from Schwartz functions: on a
Schwartz function `u` it is the Schwartz function `Op(a) u`. For `1 < p < ∞` this holds if `a` has
compact spatial support and `V` and `W` are finite-dimensional
(`TauCeti.Symbol.HasCompactSpatialSupport.hasBesselPotentialSpaceExtension`), and if `V` and `W`
are complex Hilbert spaces (`TauCeti.Symbol.IsUniform.hasBesselPotentialSpaceExtension`). The
linearity of the operator in the symbol and its compatibility with the inclusions and with
composition follow from this property alone. -/
def HasBesselPotentialSpaceExtension (a : Symbol n V W m) (ha : a.IsUniform) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : Prop :=
  ∀ (s : ℝ) (u : 𝓢(CoordinateSpace n, V)),
    a.quantizeUniformBesselPotentialSpace ha s p (toBesselPotentialSpaceCLM s p u) =
      toBesselPotentialSpaceCLM (s - m) p (quantizeUniformCLM a ha u)

namespace HasBesselPotentialSpaceExtension

variable {ha : a.IsUniform}

/-- On a Schwartz function `u`, the operator `Op(a) : H^{s,p} → H^{s - m,p}` is the Schwartz
function `Op(a) u`. -/
theorem quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM
    (h : a.HasBesselPotentialSpaceExtension ha p) (s : ℝ) (u : 𝓢(CoordinateSpace n, V)) :
    a.quantizeUniformBesselPotentialSpace ha s p (toBesselPotentialSpaceCLM s p u) =
      toBesselPotentialSpaceCLM (s - m) p (quantizeUniformCLM a ha u) :=
  h s u

/-- **Identities of tempered distributions by density.** Let `p < ∞`. If a continuous linear map
`T : H^{s,p} → 𝓢'` takes each Schwartz function `u` to the Schwartz function `Op(a) u`, then it
takes every `u ∈ H^{s,p}` to the tempered distribution of `Op(a) u`. -/
theorem toDistr_quantizeUniformBesselPotentialSpace_eq_of_forall
    (h : a.HasBesselPotentialSpaceExtension ha p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {s : ℝ}
    (T : H^{s, p}(CoordinateSpace n, V) →L[ℂ] 𝓢'(CoordinateSpace n, W))
    (hT : ∀ u : 𝓢(CoordinateSpace n, V),
      T (toBesselPotentialSpaceCLM s p u) = (quantizeUniformCLM a ha u : 𝓢'(CoordinateSpace n, W)))
    (u : H^{s, p}(CoordinateSpace n, V)) :
    (a.quantizeUniformBesselPotentialSpace ha s p u).toDistr = T u := by
  have key : BesselPotentialSpace.toDistrCLM _ _ _ _ ∘L
      a.quantizeUniformBesselPotentialSpace ha s p = T :=
    BesselPotentialSpace.continuousLinearMap_ext hp_top fun v ↦ by simp [h s v, hT v]
  simpa using congr($key u)

end HasBesselPotentialSpaceExtension

end Extension

/-- **Mapping of pseudodifferential operators with compact spatial support on `H^{s,p}`.** Let
`1 < p < ∞`. On a Schwartz function `u`, the operator `Op(a) : H^{s,p} → H^{s - m,p}` is the
Schwartz function `Op(a) u`. -/
@[simp]
theorem HasCompactSpatialSupport.quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM
    (ha : a.HasCompactSpatialSupport) (s : ℝ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (u : 𝓢(CoordinateSpace n, V)) :
    a.quantizeUniformBesselPotentialSpace ha.isUniform s p (toBesselPotentialSpaceCLM s p u) =
      toBesselPotentialSpaceCLM (s - m) p (quantizeUniformCLM a ha.isUniform u) := by
  obtain ⟨C, hC⟩ := ha.exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le s hp hp_top
  exact quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM_of_norm_le ha.isUniform
    hp_top hC u

/-- For `1 < p < ∞`, a symbol with compact spatial support has the extension property
`TauCeti.Symbol.HasBesselPotentialSpaceExtension`. -/
theorem HasCompactSpatialSupport.hasBesselPotentialSpaceExtension (ha : a.HasCompactSpatialSupport)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) : a.HasBesselPotentialSpaceExtension ha.isUniform p :=
  fun s ↦ ha.quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM s hp hp_top

/-- **Composing a quantization on `H^{s,p}` with fibre maps.** Let `1 < p < ∞`. For continuous
linear maps `L : W → W'` and `K : V' → V` of the fibres and a symbol `a` with compact spatial
support, the symbol `L ∘ a ∘ K` quantizes on `H^{s,p}` to `L ∘ Op(a) ∘ K`. This is the `H^{s,p}`
form of `TauCeti.Symbol.quantizeSobolev_map`. -/
theorem quantizeUniformBesselPotentialSpace_map {V' W' : Type*} [NormedAddCommGroup V']
    [NormedSpace ℂ V'] [CompleteSpace V'] [FiniteDimensional ℂ V'] [NormedAddCommGroup W']
    [NormedSpace ℂ W'] [CompleteSpace W'] [FiniteDimensional ℂ W']
    (ha : a.HasCompactSpatialSupport) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')} (L : W →L[ℂ] W') (K : V' →L[ℂ] V)
    (hΦ : ∀ T, Φ T = L ∘L T ∘L K) (s : ℝ) :
    (a.map Φ).quantizeUniformBesselPotentialSpace (ha.map Φ).isUniform s p =
      BesselPotentialSpace.postcomp _ _ p L ∘L
        a.quantizeUniformBesselPotentialSpace ha.isUniform s p ∘L
          BesselPotentialSpace.postcomp _ s p K := by
  have hΦ' := (ha.map Φ).hasBesselPotentialSpaceExtension hp hp_top
  have ha' := ha.hasBesselPotentialSpaceExtension hp hp_top
  refine BesselPotentialSpace.continuousLinearMap_ext hp_top fun u ↦ ?_
  rw [hΦ'.quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM,
    ha'.quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM,
    ← SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM]
  congr 1
  ext x
  simp only [quantizeUniformCLM_apply, SchwartzMap.postcompCLM_apply,
    coefficient_map_eq_comp_comp L K hΦ, quantizeSchwartzValue_comp_comp]

/-- For `p = 2`, complex Hilbert spaces as fibres and a symbol `a` of order `m` with compact
spatial support, the operator `Op(a) : H^{s,p} → H^{s - m,p}` is the operator
`TauCeti.Symbol.quantizeSobolev` on `H^s`. -/
theorem HasCompactSpatialSupport.quantizeUniformBesselPotentialSpace_two {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] {a : Symbol n H₁ H₂ m}
    (ha : a.HasCompactSpatialSupport) (s : ℝ) :
    a.quantizeUniformBesselPotentialSpace ha.isUniform s 2 = a.quantizeSobolev ha s := by
  -- Both operators extend `Op(a)` from Schwartz functions, and `quantizeSobolev` bounds it.
  have h (u : 𝓢(CoordinateSpace n, H₁)) :
      a.quantizeSobolev ha s (toBesselPotentialSpaceCLM s 2 u) =
        toBesselPotentialSpaceCLM (s - m) 2 (quantizeUniformCLM a ha.isUniform u) := by
    refine BesselPotentialSpace.ext ?_
    ext φ
    rw [toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply, toDistr_toBesselPotentialSpaceCLM]
    simp [quantizeUniformCLM_apply]
  rw [quantizeUniformBesselPotentialSpace]
  refine LinearMap.extendOfNorm_unique
    (denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top)
    ‖a.quantizeSobolev ha s‖ (fun u ↦ ?_) _ (LinearMap.ext h)
  simpa [h] using (a.quantizeSobolev ha s).le_opNorm (toBesselPotentialSpaceCLM s 2 u)

end Operator

end Symbol

end TauCeti
