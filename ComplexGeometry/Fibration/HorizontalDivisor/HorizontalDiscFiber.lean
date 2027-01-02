module

import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalDisc
import ComplexGeometry.Analysis.Hypersurface.Extremum.CompactAnalyticLevel
import ComplexGeometry.Sheaf.Open.Restriction.OpenPresentation
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalBox

/-!
# A transverse disc meets every fiber in finitely many points
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

namespace HorizontalBox

variable (H : HorizontalBox E p b x)
  {w : ℂ} [IsManifold 𝓘(ℂ) ∞ B] (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)

include hp in
theorem analyticOnNhd_disc_parameter (hw : w ∈ H.parameters) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ curveParameter b (p (H.chart.symm (w,z))))
      (closedBall (0 : ℂ) H.radius) := by
  intro z hz
  apply analyticAt_of_contMDiffAt
  have h := H.mem_box hw hz
  have h₁ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (fun t ↦ (w,t)) z :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.prodMk contDiffAt_id)
  have h₂ := (H.chart.symm.isLocalDiffeomorphAt _ _ _ (H.inside h)).contMDiffAt
  have h₃ := (contMDiffOn_curveParameter b _ (H.base _ h)).contMDiffAt
    ((chartAt ℂ b).open_source.mem_nhds (H.base _ h))
  exact h₃.comp z ((hp _).comp z (h₂.comp z h₁))

include hp in
theorem finite_inter_fiber_disc (hw : w ∈ H.parameters) (y : B) :
    (H.disc w ∩ p ⁻¹' {y}).Finite := by
  let f (z : ℂ) := curveParameter b (p (H.chart.symm (w,z)))
  have hr : (H.radius : ℂ) ∈ closedBall (0 : ℂ) H.radius := by
    simp [Complex.norm_real,abs_of_pos H.pos]
  have hn : f 0 ≠ f H.radius := by
    have he : f 0 = 0 := by
      change curveParameter b (p (H.point w)) = 0
      rw [H.point_fiber hw,curveParameter_self]
    rw [he, ne_comm]
    intro h
    have ha := H.mem_box hw hr
    have ht := (H.fiber _ ha).mp ((curveParameter_eq_zero_iff (H.base _ ha)).mp h)
    exact (Complex.ofReal_ne_zero.mpr H.pos.ne') ht
  have hfin := finite_analytic_level (isCompact_closedBall _ _)
    (convex_closedBall (0 : ℂ) H.radius).isPreconnected
    (H.analyticOnNhd_disc_parameter hp hw) (mem_closedBall_self H.pos.le) hr hn (curveParameter b y)
  apply (hfin.image (fun z ↦ H.chart.symm (w,z))).subset
  rintro q ⟨⟨z,hz,rfl⟩,hy⟩
  exact ⟨z,⟨hz,congrArg (curveParameter b) (show p (H.chart.symm (w,z)) = y from hy)⟩,rfl⟩

end HorizontalBox

end ComplexGeometry
