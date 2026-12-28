-- Adapted for Lean 4.37.0 and the existing TauCeti proofs. See vendor/README.md.
/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

public section

open Filter Set

variable {ι κ F : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Weierstrass convergence theorem, finite-coordinate form.** A locally uniform limit of
analytic maps on an open subset of a finite complex coordinate space is analytic. -/
theorem TendstoLocallyUniformlyOn.analyticOnNhd_pi
    {U : Set (ι → ℂ)} {l : Filter κ} [l.NeBot]
    {f : κ → (ι → ℂ) → F} {g : (ι → ℂ) → F}
    (hlim : TendstoLocallyUniformlyOn f g l U)
    (hf : ∀ᶠ n in l, AnalyticOnNhd ℂ (f n) U) (hU : IsOpen U) :
    AnalyticOnNhd ℂ g U := by
  classical
  have hg : ContinuousOn g U :=
    hlim.continuousOn (hf.frequently.mono fun _ hn => hn.continuousOn)
  intro y hy
  apply hg.analyticAt_of_differentiableAt_update (hU.mem_nhds hy)
  intro z hz i
  let update : ℂ → (ι → ℂ) := fun w ↦ Function.update z i w
  let V : Set ℂ := update ⁻¹' U
  have hupdate : Continuous update := by
    dsimp only [update]
    fun_prop
  have hupdate_diff : Differentiable ℂ update :=
    fun w => (hasDerivAt_update z i w).differentiableAt
  have hV : IsOpen V := hU.preimage hupdate
  have hmap : Set.MapsTo update V U := fun _ hw ↦ hw
  have hlim' : TendstoLocallyUniformlyOn
      (fun n ↦ f n ∘ update) (g ∘ update) l V :=
    hlim.comp update hmap hupdate.continuousOn
  have hfdiff : ∀ᶠ n in l, DifferentiableOn ℂ (f n ∘ update) V := by
    filter_upwards [hf] with n hn
    intro w hw
    exact (((hn.differentiableOn _ hw).differentiableAt
      (hU.mem_nhds (hmap hw))).comp w hupdate_diff.differentiableAt).differentiableWithinAt
  exact (hlim'.differentiableOn hfdiff hV).differentiableAt
    (hV.mem_nhds (show update (z i) ∈ U by simpa [update] using hz))

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The Weierstrass convergence theorem on any finite-dimensional complex normed domain. -/
theorem TendstoLocallyUniformlyOn.analyticOnNhd_of_finiteDimensional
    {U : Set E} {l : Filter κ} [l.NeBot] {f : κ → E → F} {g : E → F}
    (hlim : TendstoLocallyUniformlyOn f g l U)
    (hf : ∀ᶠ n in l, AnalyticOnNhd ℂ (f n) U) (hU : IsOpen U) :
    AnalyticOnNhd ℂ g U := by
  let e := (Module.finBasis ℂ E).equivFunL
  have hc := hlim.comp e.symm (t := e.symm ⁻¹' U) (fun _ hx => hx) e.symm.continuous.continuousOn
  have ha := hc.analyticOnNhd_pi (hf.mono fun n hn =>
    hn.comp (e.symm.toContinuousLinearMap.analyticOnNhd _) (fun _ hx => hx))
    (hU.preimage e.symm.continuous)
  intro x hx
  have hmem : e x ∈ e.symm ⁻¹' U := by simpa using hx
  simpa [Function.comp_def] using
    (ha (e x) hmem).comp_of_eq (e.toContinuousLinearMap.analyticAt x) rfl

end FiniteDimensional
