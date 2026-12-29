/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Sobolev/BesselPotential/Extension.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Extensions of Schwartz-space operators to Bessel-potential spaces

A continuous linear map `A : 𝓢(E, F) →L[ℂ] 𝓢(E, G)` *extends* to a bounded operator
`H^s(E, F) → H^r(E, G)` between Mathlib's Bessel-potential spaces `H^s = H^{s,2}` if some
`T : H^s(E, F) →L[ℂ] H^r(E, G)` agrees with `A` on Schwartz functions
(`SchwartzMap.HasSobolevExtension`). Operators such as pseudodifferential operators are first
defined and estimated on Schwartz functions, and their Sobolev mapping properties are statements of
this form.

This file proves that such extensions are closed under composition and linear combinations, that
the target order may be lowered, and that the Bessel multiplier `J^t`, the Fourier multiplier with
symbol `⟨ξ⟩ ^ t = (1 + ‖ξ‖ ^ 2) ^ (t / 2)`, extends to an operator `H^s → H^{s - t}`.

## Main declarations

* `SchwartzMap.HasSobolevExtension`: `A` extends to a bounded operator `H^s → H^r`, characterised
  by `SchwartzMap.hasSobolevExtension_iff`.
* `SchwartzMap.hasSobolevExtension_iff_exists_norm_le`: `A` extends to `H^s → H^r` exactly when
  `‖A u‖_{H^r} ≤ C ‖u‖_{H^s}` for every Schwartz function `u`, since Schwartz functions are dense
  in `H^s`.
* `SchwartzMap.hasSobolevExtension_zero`, `SchwartzMap.hasSobolevExtension_id`: the zero map and the
  identity extend.
* `SchwartzMap.HasSobolevExtension.comp`, `SchwartzMap.HasSobolevExtension.add`,
  `SchwartzMap.HasSobolevExtension.neg`, `SchwartzMap.HasSobolevExtension.smul`,
  `SchwartzMap.HasSobolevExtension.sub`: extensions compose and form a vector space.
* `SchwartzMap.HasSobolevExtension.mono`: an extension into `H^r` is one into every `H^{r'}` with
  `r' ≤ r`.
* `SchwartzMap.toDistr_apply_congr_of_comp_eq`: extensions of the same operator to different
  orders agree as maps of tempered distributions.
* `SchwartzMap.hasSobolevExtension_besselMultiplier`: `J^t` extends to `H^s → H^{s - t}`.
-/

public section

noncomputable section

open MeasureTheory
open scoped SchwartzMap BesselPotentialSpace ENNReal

namespace SchwartzMap

variable {E F G K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]

/-- A continuous linear map `A` of Schwartz spaces extends to a bounded operator `H^s → H^r`: some
continuous linear map `T : H^s(E, F) →L[ℂ] H^r(E, G)` agrees with `A` on Schwartz functions. -/
def HasSobolevExtension (A : 𝓢(E, F) →L[ℂ] 𝓢(E, G)) (s r : ℝ) : Prop :=
  ∃ T : H^{s}(E, F) →L[ℂ] H^{r}(E, G),
    T ∘L toBesselPotentialSpaceCLM s 2 = toBesselPotentialSpaceCLM r 2 ∘L A

namespace HasSobolevExtension

variable {A B : 𝓢(E, F) →L[ℂ] 𝓢(E, G)} {s r q : ℝ}

end HasSobolevExtension

section Normed

variable {F' G' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [CompleteSpace F']
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [CompleteSpace G'] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Extensions agree as tempered distributions.** Let `p < ∞`. Bounded operators
`T : H^{s,p} → H^{r,p}` and `T' : H^{s',p} → H^{r',p}` that agree with the same operator `A` on
Schwartz functions take the same tempered distribution on elements `u ∈ H^{s,p}` and
`u' ∈ H^{s',p}` with the same tempered distribution, whatever the orders. -/
theorem toDistr_apply_congr_of_comp_eq (hp_top : p ≠ ∞) {A : 𝓢(E, F') →L[ℂ] 𝓢(E, G')}
    {s r s' r' : ℝ} {T : H^{s, p}(E, F') →L[ℂ] H^{r, p}(E, G')}
    {T' : H^{s', p}(E, F') →L[ℂ] H^{r', p}(E, G')}
    (hT : T ∘L toBesselPotentialSpaceCLM s p = toBesselPotentialSpaceCLM r p ∘L A)
    (hT' : T' ∘L toBesselPotentialSpaceCLM s' p = toBesselPotentialSpaceCLM r' p ∘L A)
    {u : H^{s, p}(E, F')} {u' : H^{s', p}(E, F')} (h : u.toDistr = u'.toDistr) :
    (T u).toDistr = (T' u').toDistr := by
  -- It suffices to compare `T` with `T'` after the inclusion `H^{s,p} ⊆ H^{s',p}` for `s' ≤ s`.
  suffices key : ∀ {s r s' r' : ℝ} {T : H^{s, p}(E, F') →L[ℂ] H^{r, p}(E, G')}
      {T' : H^{s', p}(E, F') →L[ℂ] H^{r', p}(E, G')},
      T ∘L toBesselPotentialSpaceCLM s p = toBesselPotentialSpaceCLM r p ∘L A →
      T' ∘L toBesselPotentialSpaceCLM s' p = toBesselPotentialSpaceCLM r' p ∘L A →
      ∀ (hs : s' ≤ s) (u : H^{s, p}(E, F')),
        (T u).toDistr = (T' (BesselPotentialSpace.inclusion hs u)).toDistr by
    rcases le_total s' s with hs | hs
    · rw [key hT hT' hs u]
      exact congrArg _ (congrArg _ (BesselPotentialSpace.ext (by
        rw [BesselPotentialSpace.toDistr_inclusion, h])))
    · rw [key hT' hT hs u']
      exact congrArg _ (congrArg _ (BesselPotentialSpace.ext (by
        rw [BesselPotentialSpace.toDistr_inclusion, h]))).symm
  intro s r s' r' T T' hT hT' hs u
  have hTT' : BesselPotentialSpace.inclusion (min_le_left r r') ∘L T =
      BesselPotentialSpace.inclusion (min_le_right r r') ∘L T' ∘L
        BesselPotentialSpace.inclusion hs := by
    refine BesselPotentialSpace.continuousLinearMap_ext hp_top fun w ↦
      BesselPotentialSpace.ext ?_
    have h₁ := congrArg (fun T ↦ (T w).toDistr) hT
    have h₂ := congrArg (fun T ↦ (T w).toDistr) hT'
    simp only [ContinuousLinearMap.comp_apply, toDistr_toBesselPotentialSpaceCLM] at h₁ h₂
    simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM, h₁, h₂]
  simpa using congrArg (fun T ↦ (T u).toDistr) hTT'

end Normed

/-- The Bessel multiplier `J^t`, the Fourier multiplier with symbol `⟨ξ⟩ ^ t`, extends to a
bounded operator `H^s → H^r` when `r + t = s`. -/
theorem hasSobolevExtension_besselMultiplier {s r : ℝ} (t : ℝ) (h : r + t = s) :
    HasSobolevExtension (fourierMultiplierCLM F
      (fun ζ : E ↦ (((1 + ‖ζ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ))) s r := by
  refine ⟨((BesselPotentialSpace.toLpₗᵢ E F r 2).symm.toContinuousLinearEquiv :
      Lp F 2 (volume : Measure E) →L[ℂ] H^{r}(E, F)) ∘L
    ((BesselPotentialSpace.toLpₗᵢ E F s 2).toContinuousLinearEquiv :
      H^{s}(E, F) →L[ℂ] Lp F 2 (volume : Measure E)), ?_⟩
  ext1 u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesselPotentialSpace.toLpₗᵢ_apply,
    toLp_toBesselPotentialSpaceCLM, LinearIsometryEquiv.symm_apply_eq,
    fourierMultiplierCLM_one_add_norm_sq_rpow_fourierMultiplierCLM, h]

end SchwartzMap
