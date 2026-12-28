module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Removability of a countable set for continuous functions on a curve

Use the power series given by the Cauchy integral in one chart. The
exceptional set does not have to be closed or discrete.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B]

/-- Continuity is required also at the exceptional points. -/
theorem contMDiffOn_curve_of_countable_exception {f : B → ℂ} {U S : Set B}
    (ho : IsOpen U) (hc : ContinuousOn f U) (hS : S.Countable)
    (hd : ∀ b ∈ U, b ∉ S → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f b) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ f U := by
  intro b hb
  apply ContMDiffAt.contMDiffWithinAt
  let e := chartAt ℂ b
  let z₀ := e b
  let W : Set ℂ := e.target ∩ e.symm ⁻¹' U
  have hz₀ : z₀ ∈ W := by
    refine ⟨e.map_source (mem_chart_source ℂ b), ?_⟩
    change e.symm (e b) ∈ U
    rw [e.left_inv (mem_chart_source ℂ b)]
    exact hb
  have hW : IsOpen W := e.isOpen_inter_preimage_symm ho
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hz₀)
  let R : NNReal := ⟨r / 2, (half_pos hr).le⟩
  have hR : 0 < R := half_pos hr
  have hRW : Metric.closedBall z₀ R ⊆ W :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrW
  let F : ℂ → ℂ := f ∘ e.symm
  have hcont : ContinuousOn F (Metric.closedBall z₀ R) := by
    apply hc.comp (e.continuousOn_invFun.mono (fun z hz ↦ (hRW hz).1))
    intro z hz
    exact (hRW hz).2
  have hdiff : ∀ z ∈ Metric.ball z₀ R \ (e '' S), DifferentiableAt ℂ F z := by
    intro z hz
    have hzW : z ∈ W := hRW (Metric.ball_subset_closedBall hz.1)
    have hnot : e.symm z ∉ S := by
      intro h
      apply hz.2
      exact ⟨e.symm z, h, e.right_inv hzW.1⟩
    have hsymm' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ e.symm z :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas b) hzW.1
    have hsymm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm z := hsymm'.mdifferentiableAt (by simp)
    exact ((hd (e.symm z) hzW.2 hnot).comp z hsymm).differentiableAt
  have hF : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ F z₀ :=
    (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable (hS.image e) hcont hdiff hR).analyticAt.contDiffAt.contMDiffAt
  have hchart : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ e b :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas b) (mem_chart_source ℂ b)
  have hc' := hF.comp b hchart
  apply hc'.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds (mem_chart_source ℂ b)] with y hy
  change f y = f (e.symm (e y))
  rw [e.left_inv hy]

end ComplexGeometry
