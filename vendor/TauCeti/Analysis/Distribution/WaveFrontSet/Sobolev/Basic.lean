/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/WaveFrontSet/Sobolev/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Sobolev wave front sets

Let `T` be a complex distribution on an open subset `Ω` of a finite-dimensional real inner product
space `E`, and `s` a real number. The `H^s` wave front set refines the wave front set of
`Distribution.waveFrontSet` by measuring the singularities of `T` on the Sobolev scale instead of
by rapid decay: `T` is *microlocally `H^s`* at `(x, ξ)` if some test function `φ` with `φ x ≠ 0`
and some open cone `Γ` containing `ξ` make the weighted localized Fourier transform

`η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) T (φ e_η)`

square integrable on `Γ`, where `η ↦ T (φ e_η)` is the Fourier transform `Distribution.localFourier`
of the compactly supported distribution `φ T`. The weight is the symbol of Mathlib's Bessel
potential `TemperedDistribution.besselPotential`; with `Γ = E` the condition is the Fourier
description of `φ T ∈ H^s`; its comparison with `TemperedDistribution.MemSobolev` is
`Distribution.memSobolev_cutoffTempered_iff`, in
`TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Tempered`. The **`H^s` wave front set**
`Distribution.sobolevWaveFrontSet s T` consists of the `(x, ξ)` with `x ∈ Ω` and `ξ ≠ 0` at which
`T` is not microlocally `H^s`.

The point mass in dimension `d` shows how the order enters: its localized Fourier transform has
constant modulus, so it is microlocally `H^s` everywhere for `s < -d / 2`, while for `s ≥ -d / 2`
its `H^s` wave front set is the whole punctured fibre over the point, since the weight
`(1 + ‖η‖ ^ 2) ^ s` is then not integrable over any open cone
(`TauCeti.not_integrableOn_rpow_neg_one_add_norm_sq`).

## Main declarations

* `Distribution.IsMicrolocallySobolevAt s T x ξ`: `T` is microlocally `H^s` at `(x, ξ)`.
* `Distribution.sobolevWaveFrontSet s T`: the `H^s` wave front set.

## Main results

* `Distribution.isOpen_diff_sobolevWaveFrontSet`, `Distribution.smul_mem_sobolevWaveFrontSet_iff`:
  the `H^s` wave front set is closed in `Ω × (E \ {0})` and conic in the frequency.
* `Distribution.sobolevWaveFrontSet_mono`: it grows with `s`.
* `Distribution.sobolevWaveFrontSet_subset_waveFrontSet`: it is contained in the wave front set.
* `Distribution.sobolevWaveFrontSet_smul`, `Distribution.sobolevWaveFrontSet_conj`: nonzero
  scalar multiples have the same `H^s` wave front set, and complex conjugation reflects the
  frequencies.
* `Distribution.isMicrolocallySobolevAt_neg_iff_of_mapCLM_conj_eq`: a real distribution is
  microlocally `H^s` at `(x, -ξ)` exactly when it is at `(x, ξ)`.
* `Distribution.sobolevWaveFrontSet_delta_eq_empty`, `Distribution.sobolevWaveFrontSet_delta`:
  the point mass at `x₀ ∈ Ω` has empty `H^s` wave front set for `s < -d / 2` and `H^s` wave front
  set `{x₀} × (E \ {0})` for `s ≥ -d / 2`.
* `Distribution.sobolevWaveFrontSet_compCLMOfContinuousLinearEquiv`: the `H^s` wave front set is
  invariant under linear changes of coordinates, with covectors transforming by the transpose. The
  substitution `ζ = (e⁻¹)ᵀ η` in the square integrability on a cone changes the weight
  `(1 + ‖η‖ ^ 2) ^ (s / 2)` by a bounded factor, since `η` and `(e⁻¹)ᵀ η` have comparable norms
  (`TauCeti.one_add_norm_sq_rpow_le_of_norm_le_mul`).

## References

* L. Hörmander, *Lectures on Nonlinear Hyperbolic Differential Equations*, Springer, 1997,
  §11.1 (the `H^s` wave front set).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §8.1 (the wave front
  set) and §8.2, Theorem 8.2.4 (the wave front set of a pullback, here along a linear change of
  coordinates).
-/

public section

noncomputable section

open Complex ComplexConjugate Filter MeasureTheory Module Set TopologicalSpace TestFunction
open scoped Distributions Topology RealInnerProductSpace ContDiff

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- A complex distribution `T` is **microlocally `H^s`** at `(x, ξ)` if some complex test
function `φ` with `φ x ≠ 0` and some open cone `Γ` containing `ξ` make the weighted localized
Fourier transform `η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) localFourier T φ η` square integrable on `Γ`. -/
def IsMicrolocallySobolevAt (s : ℝ) (T : 𝓓'(Ω, ℂ)) (x ξ : E) : Prop :=
  ∃ φ : 𝓓(Ω, ℂ), φ x ≠ 0 ∧ ∃ Γ : Set E, IsOpen Γ ∧ ξ ∈ Γ ∧
    (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
    MemLp (fun η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) • T.localFourier φ η) 2 (volume.restrict Γ)

/-- Unfolds `IsMicrolocallySobolevAt` into its cutoff, cone and integrability witnesses. -/
theorem isMicrolocallySobolevAt_iff {s : ℝ} {T : 𝓓'(Ω, ℂ)} {x ξ : E} :
    T.IsMicrolocallySobolevAt s x ξ ↔
      ∃ φ : 𝓓(Ω, ℂ), φ x ≠ 0 ∧ ∃ Γ : Set E, IsOpen Γ ∧ ξ ∈ Γ ∧
        (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
        MemLp (fun η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) • T.localFourier φ η) 2 (volume.restrict Γ) :=
  Iff.rfl

/-- A distribution can only be microlocally `H^s` over points of its domain. -/
theorem IsMicrolocallySobolevAt.mem {s : ℝ} {T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (h : T.IsMicrolocallySobolevAt s x ξ) : x ∈ Ω := by
  obtain ⟨φ, hφ, -⟩ := h
  exact φ.tsupport_subset (subset_tsupport _ hφ)

/-- The **`H^s` wave front set** of a complex distribution `T` on `Ω`: the pairs `(x, ξ)` with
`x ∈ Ω` and `ξ ≠ 0` at which `T` is not microlocally `H^s`. -/
def sobolevWaveFrontSet (s : ℝ) (T : 𝓓'(Ω, ℂ)) : Set (E × E) :=
  {p | p.1 ∈ Ω ∧ p.2 ≠ 0 ∧ ¬ T.IsMicrolocallySobolevAt s p.1 p.2}

@[simp]
theorem mem_sobolevWaveFrontSet_iff {s : ℝ} {T : 𝓓'(Ω, ℂ)} {x ξ : E} :
    (x, ξ) ∈ T.sobolevWaveFrontSet s ↔ x ∈ Ω ∧ ξ ≠ 0 ∧ ¬ T.IsMicrolocallySobolevAt s x ξ :=
  Iff.rfl

omit [FiniteDimensional ℝ E] in
/-- The weighted localized Fourier transform is continuous, hence measurable. -/
private theorem aestronglyMeasurable_weight_smul_localFourier (s : ℝ) (T : 𝓓'(Ω, ℂ))
    (φ : 𝓓(Ω, ℂ)) (μ : Measure E) :
    AEStronglyMeasurable (fun η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) • T.localFourier φ η) μ :=
  ((Function.hasTemperateGrowth_one_add_norm_sq_rpow E (s / 2)).1.continuous.smul
    (T.continuous_localFourier φ)).aestronglyMeasurable

/-! ### Cones, openness and the order -/

omit [FiniteDimensional ℝ E] in
/-- Square integrability of the weighted localized Fourier transform passes to lower orders: the
weight `(1 + ‖η‖ ^ 2) ^ (t / 2)` is at most `(1 + ‖η‖ ^ 2) ^ (s / 2)` for `t ≤ s`. -/
theorem memLp_one_add_norm_sq_rpow_smul_localFourier_of_le {s t : ℝ} {T : 𝓓'(Ω, ℂ)}
    {φ : 𝓓(Ω, ℂ)} {μ : Measure E}
    (h : MemLp (fun η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) • T.localFourier φ η) 2 μ) (hts : t ≤ s) :
    MemLp (fun η ↦ (1 + ‖η‖ ^ 2) ^ (t / 2) • T.localFourier φ η) 2 μ := by
  refine h.mono (aestronglyMeasurable_weight_smul_localFourier t T φ _) (.of_forall fun η ↦ ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  gcongr
  · nlinarith [sq_nonneg ‖η‖]

/-- Being microlocally `H^s` implies being microlocally `H^t` for every `t ≤ s`. -/
theorem IsMicrolocallySobolevAt.mono {s t : ℝ} {T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (h : T.IsMicrolocallySobolevAt s x ξ) (hts : t ≤ s) : T.IsMicrolocallySobolevAt t x ξ := by
  obtain ⟨φ, hφ, Γ, hΓ, hξ, hcone, hL⟩ := h
  exact ⟨φ, hφ, Γ, hΓ, hξ, hcone, memLp_one_add_norm_sq_rpow_smul_localFourier_of_le hL hts⟩

/-- A distribution whose weighted localized Fourier transform, for a cutoff not vanishing at
`x`, is square integrable on all of `E` is microlocally `H^s` at `x` in every direction. -/
theorem isMicrolocallySobolevAt_of_memLp {s : ℝ} {T : 𝓓'(Ω, ℂ)} {x : E} {φ : 𝓓(Ω, ℂ)}
    (hφ : φ x ≠ 0) (h : MemLp (fun η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) • T.localFourier φ η) 2)
    (ξ : E) : T.IsMicrolocallySobolevAt s x ξ :=
  ⟨φ, hφ, univ, isOpen_univ, mem_univ ξ, fun _ _ _ _ ↦ mem_univ _, by
    rwa [Measure.restrict_univ]⟩

/-! ### Comparison with the wave front set -/

/-- Microlocal smoothness implies being microlocally `H^s` for every `s`. -/
theorem IsMicrolocallySmoothAt.isMicrolocallySobolevAt {T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (h : T.IsMicrolocallySmoothAt x ξ) (s : ℝ) : T.IsMicrolocallySobolevAt s x ξ := by
  obtain ⟨k, hk⟩ := exists_nat_ge s
  refine IsMicrolocallySobolevAt.mono ?_ hk
  obtain ⟨φ, hφ, Γ, hΓ, hξ, hcone, hdecay⟩ := isMicrolocallySmoothAt_iff.1 h
  obtain ⟨C, hC⟩ := hdecay (k + finrank ℝ E + 1)
  refine ⟨φ, hφ, Γ, hΓ, hξ, hcone, (((TauCeti.memLp_two_one_add_norm_rpow_neg (V := E) volume
    (r := finrank ℝ E + 1) (by linarith)).const_mul C).restrict Γ).mono
    (aestronglyMeasurable_weight_smul_localFourier _ T φ _)
    ((ae_restrict_iff' hΓ.measurableSet).2 (.of_forall fun η hη ↦ ?_))⟩
  -- With `a = 1 + ‖η‖`, the weight is at most `a ^ k` and the decay bound gives
  -- `a ^ (k + d + 1) ‖localFourier T φ η‖ ≤ C`.
  set a := 1 + ‖η‖
  have ha : 1 ≤ a := le_add_of_nonneg_right (norm_nonneg η)
  have hw : (1 + ‖η‖ ^ 2) ^ ((k : ℝ) / 2) ≤ a ^ k := by
    calc (1 + ‖η‖ ^ 2) ^ ((k : ℝ) / 2) ≤ (a ^ 2) ^ ((k : ℝ) / 2) := by
          gcongr
          nlinarith [norm_nonneg η]
      _ = a ^ k := by rw [Real.sq_rpow_div_two (by positivity), Real.rpow_natCast]
  have hpow : a ^ (-((finrank ℝ E : ℝ) + 1)) = (a ^ (finrank ℝ E + 1))⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast, Nat.cast_succ]
  have hbound := hC η hη
  rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, hpow]
  refine le_trans ?_ (le_abs_self _)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (1 + ‖η‖ ^ 2) ^ ((k : ℝ) / 2) * ‖T.localFourier φ η‖ * a ^ (finrank ℝ E + 1)
      ≤ a ^ k * ‖T.localFourier φ η‖ * a ^ (finrank ℝ E + 1) := by gcongr
    _ = a ^ (k + finrank ℝ E + 1) * ‖T.localFourier φ η‖ := by ring
    _ ≤ C := hbound

/-- The `H^s` wave front set is contained in the wave front set. -/
theorem sobolevWaveFrontSet_subset_waveFrontSet (s : ℝ) (T : 𝓓'(Ω, ℂ)) :
    T.sobolevWaveFrontSet s ⊆ T.waveFrontSet := by
  rintro ⟨x, ξ⟩ ⟨hx, hξ, hT⟩
  exact mem_waveFrontSet_iff.2 ⟨hx, hξ, fun h ↦ hT (h.isMicrolocallySobolevAt s)⟩

/-- The zero distribution has empty `H^s` wave front set. -/
@[simp]
theorem sobolevWaveFrontSet_zero (s : ℝ) : (0 : 𝓓'(Ω, ℂ)).sobolevWaveFrontSet s = ∅ :=
  subset_empty_iff.1 (waveFrontSet_zero (Ω := Ω) ▸ sobolevWaveFrontSet_subset_waveFrontSet s 0)

/-! ### Scalar multiples and conjugation -/

/-- A scalar multiple of `T` is microlocally `H^s` wherever `T` is. -/
theorem IsMicrolocallySobolevAt.smul {s : ℝ} {T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (h : T.IsMicrolocallySobolevAt s x ξ) (c : ℂ) : (c • T).IsMicrolocallySobolevAt s x ξ := by
  obtain ⟨φ, hφ, Γ, hΓ, hξ, hcone, hL⟩ := h
  refine ⟨φ, hφ, Γ, hΓ, hξ, hcone, ?_⟩
  convert hL.const_smul c using 1
  funext η
  simp only [localFourier_smul, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

/-- A scalar multiple of `T` has `H^s` wave front set contained in that of `T`. -/
theorem sobolevWaveFrontSet_smul_subset (s : ℝ) (c : ℂ) (T : 𝓓'(Ω, ℂ)) :
    (c • T).sobolevWaveFrontSet s ⊆ T.sobolevWaveFrontSet s :=
  fun _ ⟨hx, hξ, hT⟩ ↦ ⟨hx, hξ, fun h ↦ hT (h.smul c)⟩

/-! ### Point masses -/

/-! ### Linear changes of coordinates -/

section LinearEquiv

open scoped InnerProduct

variable {V : Opens E}

end LinearEquiv

end Distribution
