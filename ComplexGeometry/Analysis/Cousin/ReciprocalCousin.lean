module

import ComplexGeometry.Analysis.Cousin.ExteriorCauchy
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Analysis.Cauchy.AnnulusCauchy

/-!
# A scalar Cousin decomposition in reciprocal slope coordinates
-/

@[expose] public noncomputable section

open Filter Set Metric Complex Real
open scoped Topology

namespace ComplexGeometry

/-- The two functions live in the coordinates of the two charts of a
point blow-up. For the second chart the first parameter is recovered
by multiplication, including on the exceptional curve. -/
theorem exists_reciprocal_cousin {F : ℂ × ℂ → ℂ} {R r : ℝ} (hR : 1 < R)
    (hf : ∀ x : ℂ, ‖x‖ < r → ∀ z : ℂ, R⁻¹ ≤ ‖z‖ → ‖z‖ ≤ R → AnalyticAt ℂ F (x,z)) :
    ∃ A B : ℂ × ℂ → ℂ,
      (∀ x z : ℂ, ‖x‖ < r → ‖z‖ < R → AnalyticAt ℂ A (x,z)) ∧
      (∀ y w : ℂ, ‖y*w‖ < r → ‖w‖ < R → AnalyticAt ℂ B (y,w)) ∧
      (∀ y, B (y,0) = 0) ∧
      ∀ x z : ℂ, ‖x‖ < r → R⁻¹ < ‖z‖ → ‖z‖ < R → F (x,z) = A (x,z) - B (x*z,z⁻¹) := by
  have hp := zero_lt_one.trans hR
  have hh := inv_pos.mpr hp
  have hl : R⁻¹ ≤ R := ((inv_lt_one_of_one_lt₀ hR).trans hR).le
  let A := fun p : ℂ × ℂ ↦ discCauchy (fun w ↦ F (p.1,w)) 0 R p.2
  let C := fun p : ℂ × ℂ ↦ exteriorCauchy (fun w ↦ F (p.1,w)) R⁻¹ p.2
  let B := fun p : ℂ × ℂ ↦ C (p.1*p.2,p.2)
  refine ⟨A,B,?_,?_,?_,?_⟩
  · intro x z hx hz
    apply analyticAt_discCauchy (F := F) _ (mem_ball_zero_iff.mpr hz)
    intro t ht
    rw [mem_sphere_zero_iff_norm] at ht
    exact hf _ hx _ (hl.trans ht.ge) ht.le
  · intro y w hy hw
    have h : AnalyticAt ℂ C (y*w,w) := by
      refine analyticAt_exteriorCauchy (F := F) hh.le ?_ ((inv_mul_lt_iff₀ hp).mpr ?_)
      · intro t ht
        rw [mem_sphere_zero_iff_norm] at ht
        exact hf _ hy _ ht.ge (ht.le.trans hl)
      · simpa
    exact h.comp_of_eq ((analyticAt_fst.mul analyticAt_snd).prod analyticAt_snd) rfl
  · intro y
    exact exteriorCauchy_zero _ _
  · intro x z hx hz ht
    have hn := norm_pos_iff.mp (hh.trans hz)
    have hd : DifferentiableOn ℂ (fun t ↦ F (x,t))
        (closedBall (0 : ℂ) R \ ball 0 R⁻¹) := by
      intro t h
      have ha := hf x hx t (not_lt.mp (mt mem_ball_zero_iff.mpr h.2))
        (mem_closedBall_zero_iff.mp h.1)
      exact (ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt
    have he := discCauchy_sub_discCauchy hh hd
      (z := z) ⟨mem_ball_zero_iff.mpr ht,mt mem_closedBall_zero_iff.mp hz.not_ge⟩
    simpa only [A,B,C,mul_inv_cancel_right₀ hn,exteriorCauchy_inv _ _ hn] using he.symm

end ComplexGeometry
