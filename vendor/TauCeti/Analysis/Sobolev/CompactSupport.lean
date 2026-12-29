/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Sobolev/CompactSupport.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Extension by zero of weak derivatives

Extending a weakly differentiable function by zero across `∂Ω` destroys weak differentiability in
general: the jump along the boundary contributes a singular term that no locally integrable
function represents. If the value and derivative vanish almost everywhere off a closed set `K`
with `V ∩ K ⊆ Ω`, they extend by zero from `Ω` to `V`. This permits the support to meet the
boundary of `V`, avoiding only the artificial boundary introduced by localization.

The compact-support case follows by taking `V = ⊤`: when `K` is compact and contained in `Ω`,
the extension is weakly differentiable on the whole space. No regularity of `∂Ω` is assumed.

## The argument

Each test function `φ` on `V` is localized near its compact support intersected with `K`.
A smooth cutoff `χ` equal to `1` on a neighbourhood of this intersection and compactly supported
inside `Ω` (`IsCompact.exists_contDiff_cutoff`) turns `χ φ` into a test function on `Ω`.
The cutoff leaves both test pairings unchanged where the value and derivative can be nonzero.
The compact-support statements `indicator_of_isCompact` are corollaries of
`indicator_of_isClosed`.

## Main declarations

* `TauCeti.HasWeakLineDerivOn.indicator_of_isClosed`: relative directional zero extension.
* `TauCeti.HasWeakFDerivOn.indicator_of_isClosed`: its Fréchet form.
* `TauCeti.HasWeakLineDerivOn.indicator_of_isCompact`: whole-space compact-support extension.
* `TauCeti.HasWeakFDerivOn.indicator_of_isCompact`: its Fréchet form.

## References

L. C. Evans, *Partial Differential Equations*, §5.3.3, and H. Brezis, *Functional Analysis,
Sobolev Spaces and Partial Differential Equations*, Lemma 9.5. The relative argument imposes
the support condition only inside the target domain.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Distributions

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} {Ω V : Opens E} {u u' : E → F} {v : E} {K : Set E}

omit [FiniteDimensional ℝ E] in
/-- Replacing a test function `φ` on `V` by its localization `ψ = χ φ` leaves the pairing of
`φ`'s directional derivative with the extension by zero unchanged, where `χ` is `1` near
`tsupport φ ∩ K` and `ψ` is a test function on `Ω`. -/
private theorem indicator_lineDeriv_smul_ae_eq (hKV : (V : Set E) ∩ K ⊆ Ω)
    (hu : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → u x = 0) {φ : 𝓓(V, ℝ)} {ψ : 𝓓(Ω, ℝ)} {χ : E → ℝ}
    (hψ : (ψ : E → ℝ) = χ * (φ : E → ℝ))
    (hone : ∀ x ∈ tsupport (φ : E → ℝ) ∩ K, χ =ᶠ[nhds x] fun _ => (1 : ℝ)) :
    (fun x => lineDeriv ℝ (φ : E → ℝ) x v • (Ω : Set E).indicator u x) =ᵐ[μ]
      fun x => lineDeriv ℝ (ψ : E → ℝ) x v • u x := by
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hu] with x hx
  by_cases hxφ : x ∈ tsupport (φ : E → ℝ)
  · by_cases hxK : x ∈ K
    · have hxΩ := hKV ⟨φ.tsupport_subset hxφ, hxK⟩
      have heq : (ψ : E → ℝ) =ᶠ[nhds x] (φ : E → ℝ) := by
        filter_upwards [hone x ⟨hxφ, hxK⟩] with y hy
        simp [hψ, hy]
      rw [indicator_of_mem hxΩ, heq.lineDeriv_eq]
    · by_cases hxΩ : x ∈ (Ω : Set E)
      · simp [indicator_of_mem hxΩ, hx hxΩ hxK]
      · rw [indicator_of_notMem hxΩ]
        have hxψ : x ∉ tsupport (ψ : E → ℝ) := fun hxψ =>
          hxΩ (ψ.tsupport_subset hxψ)
        simp [lineDeriv_of_notMem_tsupport hxψ v]
  · have hxψ : x ∉ tsupport (ψ : E → ℝ) := fun hxψ =>
      hxφ (tsupport_mul_subset_right (by rw [hψ, Pi.mul_def] at hxψ; exact hxψ))
    simp [lineDeriv_of_notMem_tsupport hxφ v,
      lineDeriv_of_notMem_tsupport hxψ v]

omit [FiniteDimensional ℝ E] in
/-- Replacing a test function `φ` on `V` by its localization `ψ = χ φ` leaves the pairing of
`φ` with the extension by zero unchanged, where `χ` is `1` near `tsupport φ ∩ K` and supported
in `Ω`, and `ψ` is a test function on `Ω`. -/
private theorem indicator_smul_ae_eq (hKV : (V : Set E) ∩ K ⊆ Ω)
    (hu' : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → u' x = 0) {φ : 𝓓(V, ℝ)} {ψ : 𝓓(Ω, ℝ)} {χ : E → ℝ}
    (hψ : (ψ : E → ℝ) = χ * (φ : E → ℝ))
    (hone : ∀ x ∈ tsupport (φ : E → ℝ) ∩ K, χ =ᶠ[nhds x] fun _ => (1 : ℝ))
    (hχΩ : tsupport χ ⊆ Ω) :
    (fun x => (φ : E → ℝ) x • (Ω : Set E).indicator u' x) =ᵐ[μ]
      fun x => (ψ : E → ℝ) x • u' x := by
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hu'] with x hx
  by_cases hxφ : x ∈ tsupport (φ : E → ℝ)
  · by_cases hxK : x ∈ K
    · simp [hψ, (hone x ⟨hxφ, hxK⟩).eq_of_nhds,
        indicator_of_mem (hKV ⟨φ.tsupport_subset hxφ, hxK⟩)]
    · by_cases hxΩ : x ∈ (Ω : Set E)
      · simp [hψ, indicator_of_mem hxΩ, hx hxΩ hxK]
      · have hχzero : χ x = 0 := image_eq_zero_of_notMem_tsupport
          (fun hxχ => hxΩ (hχΩ hxχ))
        simp [hψ, indicator_of_notMem hxΩ, hχzero]
  · simp [hψ, image_eq_zero_of_notMem_tsupport hxφ]

/-- Weak directional derivatives extend by zero to `V` if the value and derivative vanish
almost everywhere off a closed `K` whose intersection with `V` lies in `Ω`. No boundary
condition on the part of `∂Ω` outside `V` is required. -/
theorem HasWeakLineDerivOn.indicator_of_isClosed (h : HasWeakLineDerivOn μ Ω u u' v)
    (hK : IsClosed K) (hKV : (V : Set E) ∩ K ⊆ Ω)
    (hu : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → u x = 0)
    (hu' : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → u' x = 0) :
    HasWeakLineDerivOn μ V ((Ω : Set E).indicator u) ((Ω : Set E).indicator u') v := by
  rw [hasWeakLineDerivOn_iff_testFunction]
  refine ⟨h.completeSpace,
    h.locallyIntegrableOn.indicator_of_isClosed Ω.isOpen.measurableSet.nullMeasurableSet
      V.isOpen.isLocallyClosed hK hKV hu,
    h.locallyIntegrableOn_deriv.indicator_of_isClosed
      Ω.isOpen.measurableSet.nullMeasurableSet V.isOpen.isLocallyClosed hK hKV hu', ?_⟩
  intro φ
  -- Only the compact part of the test support that meets `K` needs a cutoff.
  have hC : IsCompact (tsupport (φ : E → ℝ) ∩ K) := φ.hasCompactSupport.inter_right hK
  obtain ⟨χ, hχ, -, hχone, -, hχΩ⟩ := hC.exists_contDiff_cutoff_eventuallyEq_one Ω.isOpen
    (fun x hx => hKV ⟨φ.tsupport_subset hx.1, hx.2⟩)
  let ψ : 𝓓(Ω, ℝ) := ⟨χ * (φ : E → ℝ), hχ.mul φ.contDiff,
    φ.hasCompactSupport.mul_left, tsupport_mul_subset_left.trans hχΩ⟩
  have hψ : (ψ : E → ℝ) = χ * (φ : E → ℝ) := TestFunction.coe_mk
  have hone (x : E) (hx : x ∈ tsupport (φ : E → ℝ) ∩ K) :
      χ =ᶠ[nhds x] fun _ => (1 : ℝ) := hχone x hx
  -- The cutoff leaves both test pairings unchanged where the jet can be nonzero.
  have hleft := indicator_lineDeriv_smul_ae_eq (v := v) hKV hu hψ hone
  have hright := indicator_smul_ae_eq hKV hu' hψ hone hχΩ
  rw [integral_congr_ae hleft, integral_congr_ae hright]
  exact h.integral_lineDeriv_smul_eq_neg_integral_smul ψ

variable {mu : Measure E} {Omega : Opens E}

end TauCeti
