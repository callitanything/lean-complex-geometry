module

import ComplexGeometry.Analysis.Cauchy.AnnulusSlope
public import ComplexGeometry.Analysis.Preparation.DiscCauchy

/-!
# Cauchy's formula with two boundary circles
-/

@[expose] public noncomputable section

open Filter Set Metric Complex Real
open scoped Topology

namespace ComplexGeometry

/-- The inner circle has the same parametrization as the outer circle,
so its contribution occurs with a minus sign. -/
theorem discCauchy_sub_discCauchy {f : ℂ → ℂ} {r R : ℝ} {c z : ℂ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (closedBall c R \ ball c r))
    (hz : z ∈ ball c R \ closedBall c r) :
    discCauchy f c R z - discCauchy f c r z = f z := by
  have hlt : r < R := (lt_of_not_ge (mt mem_closedBall.mpr hz.2)).trans (mem_ball.mp hz.1)
  have hi : sphere c r ⊆ closedBall c R \ ball c r := by
    intro w hw
    rw [mem_sphere] at hw
    exact ⟨mem_closedBall.mpr (hw.le.trans hlt.le),mt mem_ball.mp (not_lt.mpr hw.ge)⟩
  have ho : sphere c R ⊆ closedBall c R \ ball c r := by
    intro w hw
    rw [mem_sphere] at hw
    exact ⟨mem_closedBall.mpr hw.le,mt mem_ball.mp (not_lt.mpr (hlt.le.trans hw.ge))⟩
  have hn (w : ℂ) (hw : w ∈ ball c R \ closedBall c r) :
      closedBall c R \ ball c r ∈ 𝓝 w :=
    mem_of_superset ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hw)
      (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall)
  have hd := (Complex.differentiableOn_dslope (hn z hz)).mpr hf
  have he := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hr hlt.le Set.countable_empty hd.continuousOn
    (fun w hw ↦ hd.differentiableAt (hn w hw.1))
  have h₁ := discCauchy_sub_const (hr.trans hlt).le (hf.continuousOn.mono ho)
    (fun hw ↦ (mem_ball.mp hz.1).ne (mem_sphere.mp hw))
  have h₂ := discCauchy_sub_const hr.le (hf.continuousOn.mono hi)
    (fun hw ↦ hz.2 (sphere_subset_closedBall hw))
  rw [he,discCauchy_eq (fun _ _ ↦ analyticAt_const) hz.1] at h₁
  rw [discCauchy_const_of_notMem hr.le hz.2,sub_zero] at h₂
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm,h₂]; exact sub_eq_iff_eq_add.mp h₁)

end ComplexGeometry
