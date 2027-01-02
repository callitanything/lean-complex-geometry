module

import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import ComplexGeometry.Analysis.PuncturedSpace.Hopf
import TauCeti.Analysis.Complex.Hartogs

/-!
# Vanishing for invariant pluricanonical coefficients on punctured space

A family of holomorphic maps on a fixed open ball taking values arbitrarily
close to the puncture suffices for vanishing. Hartogs extension bounds the
coefficient and Schwarz's lemma makes the Jacobian determinants small.
-/

public section

open Function Set Metric
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem eq_zero_of_small_lifts (hd : 2 ≤ Module.finrank ℂ E)
    {m : ℕ} (hm : 0 < m) {f : E → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    {w : E} {r : ℝ} (hr : 0 < r) (hb : ball w r ⊆ {0}ᶜ)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ A : E → E, DifferentiableOn ℂ A (ball w r) ∧
      MapsTo A (ball w r) (ball 0 ε ∩ {0}ᶜ) ∧
      ∀ x ∈ ball w r, f (A x) * jacobian A x ^ m = f x) :
    EqOn f 0 {0}ᶜ := by
  classical
  have hdpos : 0 < Module.finrank ℂ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdpos
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨F, hF, hFf⟩ := TauCeti.exists_differentiable_eqOn_compl_singleton hd (0 : E) hf
  let P : E × (E →L[ℂ] E) → ℂ := fun q ↦ F q.1 * q.2.det ^ m
  have hP : Continuous P := by
    exact (hF.continuous.comp continuous_fst).mul
      ((ContinuousLinearMap.continuous_det.comp continuous_snd).pow m)
  have hP0 : P (0, 0) = 0 := by
    change F 0 * (LinearMap.det (0 : E →ₗ[ℂ] E)) ^ m = 0
    simp [hdpos.ne', hm.ne']
  have hlocal : ∀ x ∈ ball w r, F x = 0 := by
    intro x hx
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hx)
    apply norm_eq_zero.mp
    apply le_antisymm ?_ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨δ, hδ, hδP⟩ := Metric.continuousAt_iff.mp (hP.continuousAt (x := (0, 0))) η hη
    let ε := min (δ / 2) (δ * ρ / 4)
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    have hεδ : ε ≤ δ / 2 := min_le_left _ _
    have hερ : ε ≤ δ * ρ / 4 := min_le_right _ _
    obtain ⟨A, hA, hmaps, hinv⟩ := hl ε hε
    have hAx := hmaps hx
    have hmap : MapsTo A (ball x ρ) (closedBall (A x) (2 * ε)) := by
      intro z hz
      have hzA := (hmaps (hρsub hz)).1
      rw [mem_ball_zero_iff] at hzA
      have hxA := hAx.1
      rw [mem_ball_zero_iff] at hxA
      rw [mem_closedBall_iff_norm]
      have hh := norm_sub_le (A z) (A x)
      linarith
    have hderiv := Complex.norm_fderiv_le_div_of_mapsTo_ball
      (hA.mono hρsub) hmap hρ
    have hderivδ : ‖fderiv ℂ A x‖ < δ := by
      have hle : (2 * ε) / ρ ≤ δ / 2 := by
        apply (div_le_iff₀ hρ).2
        nlinarith
      linarith
    have hAxδ : ‖A x‖ < δ := by
      have hx' := hAx.1
      rw [mem_ball_zero_iff] at hx'
      linarith
    have hdist : dist (A x, fderiv ℂ A x) (0, 0) < δ := by
      change dist (A x, fderiv ℂ A x) (0 : E × (E →L[ℂ] E)) < δ
      rw [dist_zero_right, Prod.norm_def]
      exact max_lt hAxδ hderivδ
    have hval := hδP hdist
    have hFx : F x = f x := hFf (hb hx)
    have hFA : F (A x) = f (A x) := hFf hAx.2
    have hresult : P (A x, fderiv ℂ A x) = F x := by
      simp only [P, hFA, hFx]
      exact hinv x hx
    rw [hresult, hP0, dist_zero_right] at hval
    linarith
  have hFa : AnalyticOnNhd ℂ F Set.univ :=
    hF.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
  have hevent : F =ᶠ[𝓝 w] (0 : E → ℂ) := by
    filter_upwards [ball_mem_nhds w hr] with x hx
    exact hlocal x hx
  have hFzero : F = 0 := hFa.eq_of_eventuallyEq analyticOnNhd_const hevent
  intro x hx
  rw [← hFf hx, hFzero]

end ComplexGeometry
