/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/TestFunction/ChangeOfVariables.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Distribution.TestFunction.Pullback
public import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Pushforward of test densities along a change of variables

Let `e` be a smooth open partial homeomorphism of a finite-dimensional real normed space `E` whose
inverse is smooth as well, so `e` is a diffeomorphism from its source onto its target. Let `U` be an
open subset of the source and `Ω` an open set containing `e '' U`. A test function `φ` on `U`,
read as a density, pushes forward along `e` to the test function on `Ω`

`(e_* φ) y = |det D e⁻¹ (y)| φ (e⁻¹ y)` for `y` in the target of `e`, and `0` elsewhere.

The factor `|det D e⁻¹|` is the Jacobian of the change of variables `x = e⁻¹ y`, so integrating
against `e_* φ` is integrating against `φ` after composing with `e`:
`∫ (e_* φ) f = ∫ φ (f ∘ e)` for every additive Haar measure
(`TestFunction.integral_pushforwardCLM_smul`). The pushforward is continuous for the LF topology of
test functions. Its transpose pulls distributions back along `e`, see
`TauCeti.Analysis.Distribution.ChangeOfVariables`.

The pushforward is the nonlinear analogue of `ContinuousLinearEquiv.transportTestFunction`, which
carries no Jacobian factor, and the compactly supported analogue of `SchwartzMap.pushforwardCLM`.
Continuity is proved by reducing to `TestFunction.cutoffCompCLM`: on test functions supported in
a fixed compact set `K ⊆ U`, the Jacobian may be replaced by a test function on the target that
agrees with it on `e '' K`.

## Main declarations

* `TestFunction.pushforwardCLM`: the pushforward `φ ↦ e_* φ`, as a continuous linear map
  `𝓓(U, F) →L[ℝ] 𝓓(Ω, F)`.
* `TestFunction.pushforwardCLM_apply_of_mem`, `TestFunction.pushforwardCLM_apply_of_notMem`: its
  values on and off the target of `e`; `TestFunction.pushforwardCLM_apply_of_mem_source`: its value
  `|det D e (x)|⁻¹ φ x` at `e x`.
* `TestFunction.tsupport_pushforwardCLM_subset`: `supp e_* φ ⊆ e '' supp φ`.
* `TestFunction.integral_pushforwardCLM_smul`: the change of variables `∫ (e_* φ) f = ∫ φ (f ∘ e)`.
* `TestFunction.pushforwardCLM_refl`: pushing forward along the identity is extension by zero.
* `TestFunction.pushforwardCLM_trans`: pushing forward along `e₁.trans e₂` is pushing forward along
  `e₁` and then along `e₂`.
* `TestFunction.pushforwardCLM_pushforwardCLM_symm`,
  `TestFunction.pushforwardCLM_symm_pushforwardCLM`: pushing forward along `e` and `e⁻¹` are
  inverse to each other.
* `TestFunction.postcompCLM_pushforwardCLM`, `TestFunction.monoCLM_pushforwardCLM`: the pushforward
  commutes with postcomposition by a continuous linear map, for instance with real and imaginary
  parts, and with extension by zero to larger open sets.
* `TestFunction.pushforwardCLM_smulLeftCLMOfContDiffOn`: `e_* ((g ∘ e) φ) = g e_* φ` for `g`
  smooth on `Ω`.
* `TestFunction.pushforwardCLM_eq_smul_transportTestFunction`: along a continuous linear
  automorphism `L`, the pushforward is `|det L|⁻¹` times
  `ContinuousLinearEquiv.transportTestFunction`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §6.1.
-/

public section

noncomputable section

open Set Filter TopologicalSpace MeasureTheory
open scoped Topology Distributions

namespace TestFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : OpenPartialHomeomorph E E} {U V Ω : Opens E}

section Jacobian

variable (he : ContDiffOn ℝ (⊤ : ℕ∞) e e.source) (he' : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target)
include he he'

/-- On a compact set `K` mapped by `e` into `Ω`, the Jacobian agrees with a test function on the
part of `Ω` inside the target of `e`. -/
private theorem exists_eqOn_abs_det_fderiv_symm [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsCompact K) (hKs : K ⊆ e.source) (hKΩ : MapsTo e K Ω) :
    ∃ ρ : 𝓓(⟨e.target, e.open_target⟩ ⊓ Ω, ℝ),
      EqOn ρ (fun y ↦ |(fderiv ℝ e.symm y).det|) (e '' K) := by
  have hL : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKs)
  have hLW : e '' K ⊆ ((⟨e.target, e.open_target⟩ ⊓ Ω : Opens E) : Set E) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨e.map_source (hKs hx), hKΩ hx⟩
  obtain ⟨χ, hχ, -⟩ := exists_eventually_eq_one (n := (⊤ : ℕ∞)) hL hLW
  -- On the target the Jacobian is smooth, since its determinant does not vanish there.
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ |(fderiv ℝ e.symm y).det|)
      (⟨e.target, e.open_target⟩ ⊓ Ω : Opens E) :=
    (e.symm.contDiffOn_abs_det_fderiv_of_contDiffOn (by simp) he' he).mono fun _ hy ↦ hy.1
  obtain ⟨ρ, hρ⟩ := exists_coe_eq_smul_of_contDiffOn hg χ
  exact ⟨ρ, fun y hy ↦ by simp [hρ, hχ.self_of_nhdsSet y hy]⟩

end Jacobian

variable [FiniteDimensional ℝ E]

/-- The pointwise pushforward of a density `φ` along `e`. -/
private def pushforwardFun (e : OpenPartialHomeomorph E E) (φ : E → F) : E → F :=
  e.target.indicator fun y ↦ |(fderiv ℝ e.symm y).det| • φ (e.symm y)

/-- The pushforward of test functions supported in a compact set `K`, through a test function `ρ`
agreeing with the Jacobian on `e '' K`. -/
private def pushforwardOfCompact (he' : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target)
    (ρ : 𝓓(⟨e.target, e.open_target⟩ ⊓ Ω, ℝ)) : 𝓓(U, F) →L[ℝ] 𝓓(Ω, F) :=
  monoCLM ℝ ∘L cutoffCompCLM ρ e.symm (he'.mono fun _ hy ↦ hy.1)

omit [FiniteDimensional ℝ E] in
private theorem coe_pushforwardOfCompact (he' : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target)
    {K : Set E} {ρ : 𝓓(⟨e.target, e.open_target⟩ ⊓ Ω, ℝ)}
    (hρ : EqOn ρ (fun y ↦ |(fderiv ℝ e.symm y).det|) (e '' K)) {φ : 𝓓(U, F)}
    (hφ : tsupport φ ⊆ K) : ⇑(pushforwardOfCompact he' ρ φ) = pushforwardFun e φ := by
  ext y
  have hle : (⟨e.target, e.open_target⟩ ⊓ Ω : Opens E) ≤ Ω := inf_le_right
  simp only [pushforwardOfCompact, ContinuousLinearMap.comp_apply, monoCLM_apply, le_refl,
    hle, and_self, ↓reduceIte, cutoffCompCLM_apply, pushforwardFun]
  by_cases hy : y ∈ e.target
  · rw [indicator_of_mem hy]
    by_cases h0 : φ (e.symm y) = 0
    · simp [h0]
    · -- Then `e⁻¹ y ∈ K`, so `y ∈ e '' K`, where `ρ` is the Jacobian.
      have hK : e.symm y ∈ K := hφ (subset_tsupport _ h0)
      rw [hρ ⟨e.symm y, hK, e.right_inv hy⟩]
  · rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport fun h ↦ hy
      ((ρ.tsupport_subset h).1), zero_smul]

/-- A test function on the target agreeing with the Jacobian on `e '' K`. -/
private def jacobianCutoff (he : ContDiffOn ℝ (⊤ : ℕ∞) e e.source)
    (he' : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target) (hU : (U : Set E) ⊆ e.source)
    (hUΩ : MapsTo e U Ω) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    𝓓(⟨e.target, e.open_target⟩ ⊓ Ω, ℝ) :=
  (exists_eqOn_abs_det_fderiv_symm he he' hK (hKU.trans hU) (hUΩ.mono_left hKU)).choose

private theorem coe_pushforwardOfCompact_jacobianCutoff
    (he : ContDiffOn ℝ (⊤ : ℕ∞) e e.source) (he' : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target)
    (hU : (U : Set E) ⊆ e.source) (hUΩ : MapsTo e U Ω) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) {φ : 𝓓(U, F)} (hφ : tsupport φ ⊆ K) :
    ⇑(pushforwardOfCompact he' (jacobianCutoff he he' hU hUΩ hK hKU) φ) = pushforwardFun e φ :=
  coe_pushforwardOfCompact he' (exists_eqOn_abs_det_fderiv_symm he he' hK (hKU.trans hU)
    (hUΩ.mono_left hKU)).choose_spec hφ

/-- The **pushforward of test densities along a change of variables** `e`, a smooth open partial
homeomorphism with smooth inverse, from an open subset `U` of its source to an open set `Ω`
containing `e '' U`: `(e_* φ) y = |det D e⁻¹ (y)| φ (e⁻¹ y)` on the target of `e` and `0` off it
(`TestFunction.pushforwardCLM_apply_of_mem`, `TestFunction.pushforwardCLM_apply_of_notMem`).
Integrating against `e_* φ` is integrating against `φ` after composing with `e`
(`TestFunction.integral_pushforwardCLM_smul`). -/
def pushforwardCLM (e : OpenPartialHomeomorph E E) (he : ContDiffOn ℝ (⊤ : ℕ∞) e e.source)
    (he' : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target) (hU : (U : Set E) ⊆ e.source)
    (hUΩ : MapsTo e U Ω) : 𝓓(U, F) →L[ℝ] 𝓓(Ω, F) :=
  -- The pushforward of `φ` is computed through the Jacobian cutoff for its own support.
  have hcoe (φ : 𝓓(U, F)) := coe_pushforwardOfCompact_jacobianCutoff he he' hU hUΩ
    φ.hasCompactSupport φ.tsupport_subset subset_rfl
  TestFunction.mkCLM ℝ
    (fun φ ↦ pushforwardOfCompact he'
      (jacobianCutoff he he' hU hUΩ φ.hasCompactSupport φ.tsupport_subset) φ)
    (fun φ ψ ↦ by
      ext y
      simp only [add_apply, hcoe, pushforwardFun]
      by_cases hy : y ∈ e.target <;> simp [hy])
    (fun c φ ↦ by
      ext y
      simp only [smul_apply, hcoe, pushforwardFun]
      by_cases hy : y ∈ e.target <;> simp [hy, smul_comm c])
    (fun K hK ↦ by
      -- On tests supported in `K`, the pushforward is computed through the cutoff for `K`.
      have h : (fun φ : 𝓓(U, F) ↦ pushforwardOfCompact he'
            (jacobianCutoff he he' hU hUΩ φ.hasCompactSupport φ.tsupport_subset) φ) ∘
          ofSupportedIn hK = pushforwardOfCompact (U := U) (Ω := Ω) (F := F) he'
            (jacobianCutoff he he' hU hUΩ K.isCompact hK) ∘L ofSupportedInCLM ℝ hK := by
        ext φ y
        simp only [Function.comp_apply, hcoe, ContinuousLinearMap.comp_apply,
          coe_ofSupportedInCLM, coe_pushforwardOfCompact_jacobianCutoff he he' hU hUΩ
            K.isCompact hK (φ := ofSupportedIn hK φ) (ContDiffMapSupportedIn.tsupport_subset φ)]
      rw [h]
      exact ContinuousLinearMap.continuous _)

variable {he : ContDiffOn ℝ (⊤ : ℕ∞) e e.source} {he' : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target}
  {hU : (U : Set E) ⊆ e.source} {hUΩ : MapsTo e U Ω}

/-- The pushforward is `y ↦ |det D e⁻¹ (y)| φ (e⁻¹ y)` on the target of `e`, extended by zero. -/
theorem coe_pushforwardCLM (φ : 𝓓(U, F)) :
    ⇑(pushforwardCLM e he he' hU hUΩ φ) =
      e.target.indicator fun y ↦ |(fderiv ℝ e.symm y).det| • φ (e.symm y) :=
  coe_pushforwardOfCompact_jacobianCutoff he he' hU hUΩ _ _ subset_rfl

/-- On the target of `e`, the pushforward is `|det D e⁻¹ (y)| φ (e⁻¹ y)`. -/
@[simp]
theorem pushforwardCLM_apply_of_mem (φ : 𝓓(U, F)) {y : E} (hy : y ∈ e.target) :
    pushforwardCLM e he he' hU hUΩ φ y = |(fderiv ℝ e.symm y).det| • φ (e.symm y) := by
  rw [coe_pushforwardCLM, indicator_of_mem hy]

/-- Off the target of `e`, the pushforward vanishes. -/
@[simp]
theorem pushforwardCLM_apply_of_notMem (φ : 𝓓(U, F)) {y : E} (hy : y ∉ e.target) :
    pushforwardCLM e he he' hU hUΩ φ y = 0 := by
  rw [coe_pushforwardCLM, indicator_of_notMem hy]

/-- At the image of a point `x` of the source, the pushforward is `|det D e (x)|⁻¹ φ x`. -/
theorem pushforwardCLM_apply_of_mem_source (φ : 𝓓(U, F)) {x : E} (hx : x ∈ e.source) :
    pushforwardCLM e he he' hU hUΩ φ (e x) = |(fderiv ℝ e x).det|⁻¹ • φ x := by
  rw [pushforwardCLM_apply_of_mem φ (e.map_source hx), e.left_inv hx,
    e.det_fderiv_symm_apply_of_contDiffOn he he' (by simp) hx, abs_inv]

/-- The support of the pushforward of `φ` lies in the image of the support of `φ`. -/
theorem tsupport_pushforwardCLM_subset (φ : 𝓓(U, F)) :
    tsupport (pushforwardCLM e he he' hU hUΩ φ) ⊆ e '' tsupport φ := by
  have hK : IsCompact (e '' tsupport φ) :=
    φ.hasCompactSupport.isCompact.image_of_continuousOn
      (e.continuousOn.mono (φ.tsupport_subset.trans hU))
  refine closure_minimal (fun y hy ↦ ?_) hK.isClosed
  by_cases hyt : y ∈ e.target
  · rw [Function.mem_support, pushforwardCLM_apply_of_mem φ hyt] at hy
    exact ⟨e.symm y, subset_tsupport _ (right_ne_zero_of_smul hy), e.right_inv hyt⟩
  · exact absurd (pushforwardCLM_apply_of_notMem φ hyt) hy

/-- The pushforward commutes with postcomposition by a continuous linear map. -/
theorem postcompCLM_pushforwardCLM {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (φ : 𝓓(U, F)) :
    postcompCLM L (pushforwardCLM e he he' hU hUΩ φ) =
      pushforwardCLM e he he' hU hUΩ (postcompCLM L φ) := by
  ext y
  by_cases hy : y ∈ e.target <;> simp [hy]

/-- Pushing forward along `e⁻¹` and then along `e` gives back the original test function. -/
@[simp]
theorem pushforwardCLM_pushforwardCLM_symm {he₁ : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.symm.source}
    {he₁' : ContDiffOn ℝ (⊤ : ℕ∞) e.symm.symm e.symm.target} {hV : (V : Set E) ⊆ e.symm.source}
    {hVU : MapsTo e.symm V U} {hUV : MapsTo e U V} (φ : 𝓓(V, F)) :
    pushforwardCLM e he he' hU hUV (pushforwardCLM e.symm he₁ he₁' hV hVU φ) = φ := by
  ext y
  by_cases hy : y ∈ e.target
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ e.source, e x = y := ⟨e.symm y, e.map_target hy, e.right_inv hy⟩
    rw [pushforwardCLM_apply_of_mem_source _ hx, pushforwardCLM_apply_of_mem _ (by simpa using hx),
      OpenPartialHomeomorph.symm_symm, smul_smul, inv_mul_cancel₀
        (abs_ne_zero.2 (e.det_fderiv_ne_zero_of_contDiffOn he he' (by simp) hx)), one_smul]
  · rw [pushforwardCLM_apply_of_notMem _ hy,
      image_eq_zero_of_notMem_tsupport fun h : y ∈ tsupport φ ↦
        hy (by simpa using hV (φ.tsupport_subset h))]

/-- The pushforward commutes with extending test functions by zero to larger open sets. -/
theorem monoCLM_pushforwardCLM {U' Ω' : Opens E} (hU' : U' ≤ U) (hΩ' : Ω' ≤ Ω)
    {hU'' : (U' : Set E) ⊆ e.source} {hUΩ' : MapsTo e U' Ω'} (φ : 𝓓(U', F)) :
    (monoCLM ℝ (pushforwardCLM e he he' hU'' hUΩ' φ) : 𝓓(Ω, F)) =
      pushforwardCLM e he he' hU hUΩ (monoCLM ℝ φ) := by
  ext y
  simp only [monoCLM_apply, le_refl, hU', hΩ', and_self, ↓reduceIte, coe_pushforwardCLM]

end TestFunction
