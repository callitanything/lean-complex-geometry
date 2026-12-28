module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Differentiability from a parameter difference quotient

The difference in the parameter is taken with the other coordinates
held fixed. Its limit must persist when those coordinates vary.
-/

public section

open Filter
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem differentiableAt_of_parameter_slope {f : E → ℂ → ℂ} {x : E} {t c : ℂ}
    (hv : DifferentiableAt ℂ (fun y ↦ f y t) x)
    (h : Tendsto (fun p : ℂ × E ↦ (f p.2 p.1 - f p.2 t) / (p.1 - t))
      ((𝓝[≠] t) ×ˢ 𝓝 x) (𝓝 c)) :
    DifferentiableAt ℂ (fun p : E × ℂ ↦ f p.1 p.2) (x, t) := by
  classical
  let Q : ℂ × E → ℂ := fun p ↦ if p.1 = t then c else
    (f p.2 p.1 - f p.2 t) / (p.1 - t)
  have hQne : Tendsto Q ((𝓝[≠] t) ×ˢ 𝓝 x) (𝓝 c) := by
    apply h.congr'
    filter_upwards [(show ∀ᶠ z in 𝓝[≠] t, z ≠ t from self_mem_nhdsWithin).prod_mk
      (Filter.Eventually.of_forall fun _ : E ↦ True.intro)] with p hp
    simp [Q, hp.1]
  have hQeq : Tendsto Q ((pure t) ×ˢ 𝓝 x) (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(show ∀ᶠ z in pure t, z = t from by simp).prod_mk
      (Filter.Eventually.of_forall fun _ : E ↦ True.intro)] with p hp
    simp [Q, hp.1]
  have hQ : Tendsto Q (𝓝 t ×ˢ 𝓝 x) (𝓝 c) := by
    rw [← nhdsNE_sup_pure t, Filter.sup_prod, tendsto_sup]
    exact ⟨hQne, hQeq⟩
  let q : E × ℂ → ℂ := fun p ↦ Q (p.2, p.1)
  have hq : Tendsto q (𝓝 (x, t)) (𝓝 c) := by
    rw [nhds_prod_eq]
    exact hQ.comp tendsto_prod_swap
  let R : E × ℂ → ℂ := fun p ↦ (q p - c) * (p.2 - t)
  have hR : HasFDerivAt R (0 : E × ℂ →L[ℂ] ℂ) (x, t) := by
    apply HasFDerivAt.of_isLittleO
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    have hsmall := (Metric.tendsto_nhds.mp (hq.sub_const c)) ε hε
    filter_upwards [hsmall] with p hp
    simp [R]
    have hsnd : ‖p.2 - t‖ ≤ ‖p - (x, t)‖ := by
      simpa only [Prod.snd_sub] using norm_snd_le (p - (x, t))
    have hqnorm : ‖q p - c‖ ≤ ε := by simpa [dist_eq_norm] using le_of_lt hp
    calc
      ‖q p - c‖ * ‖p.2 - t‖ ≤ ε * ‖p.2 - t‖ := mul_le_mul_of_nonneg_right hqnorm (norm_nonneg _)
      _ ≤ ε * ‖p - (x, t)‖ := mul_le_mul_of_nonneg_left hsnd hε.le
  have hbase : DifferentiableAt ℂ (fun p : E × ℂ ↦ f p.1 t) (x, t) :=
    hv.comp (x, t) differentiableAt_fst
  have hlinear : DifferentiableAt ℂ (fun p : E × ℂ ↦ c * (p.2 - t)) (x, t) :=
    (differentiableAt_const c).mul (differentiableAt_snd.sub_const t)
  have heq (p : E × ℂ) : f p.1 p.2 = f p.1 t + c * (p.2 - t) + R p := by
    by_cases hp : p.2 = t
    · simp [hp, R]
    · have hn : p.2 - t ≠ 0 := sub_ne_zero.mpr hp
      have hq' : q p * (p.2 - t) = f p.1 p.2 - f p.1 t := by
        simp [q, Q, hp, hn]
      dsimp [R]
      rw [sub_mul, hq']
      ring
  exact ((hbase.add hlinear).add hR.differentiableAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ heq p)

end ComplexGeometry
