module

public import ComplexGeometry.Divisor.Equation.PlaneEquation
import ComplexGeometry.Surface.Blowup.Chart.DirectionChart
public import ComplexGeometry.Analysis.PlaneCurve.VerticalCenter
public import ComplexGeometry.Divisor.Arc.ArcOrder

/-!
# Orders along arcs in plane coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} {s : L.sections}
  {x : X} {φ : ℂ × ℂ → X} {p : ℂ × ℂ} {F : ℂ × ℂ → ℂ}

namespace IsPlaneEquation

theorem orderAlong_eq (h : IsPlaneEquation s φ F p) {c : ℂ → ℂ × ℂ}
    (hc : AnalyticAt ℂ c 0) (h0 : c 0 = p) :
    L.orderAlong s (φ ∘ c) = analyticOrderAt (F ∘ c) 0 := by
  subst p
  have hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ c 0 := contMDiffAt_iff_contDiffAt.mpr hc.contDiffAt
  obtain ⟨u,hu,hn,he⟩ := h.equation.comp hd rfl
  have ha := (L.mem_sections_iff_at_index.mp s.property _).comp 0 (h.chart.contMDiffAt.comp 0 hd)
  have hz := (curveOrderAt_eq_zero hu).mpr hn
  have hi : F ∘ c =ᶠ[𝓝 (0 : ℂ)] fun z ↦
      u z * (L.coeff s.val (L.indexAt ((φ ∘ c) 0)) ∘ φ ∘ c) z := he
  rw [← curveOrderAt_model,curveOrderAt_congr hi,curveOrderAt_mul hu ha,hz,zero_add]
  rfl

theorem orderAlong_vertical (h : IsPlaneEquation s φ F p) :
    L.orderAlong s (fun z ↦ φ (p.1,p.2+z)) = verticalOrder F p := by
  have hc : AnalyticAt ℂ (fun z ↦ (p.1,p.2+z)) 0 :=
    analyticAt_const.prod (analyticAt_const.add analyticAt_id)
  have hd : deriv (fun z ↦ p.2 + z) 0 ≠ 0 := by
    simp
  refine (h.orderAlong_eq hc (by simp)).trans ?_
  change analyticOrderAt ((fun t ↦ F (p.1,t)) ∘ (fun z ↦ p.2 + z)) 0 = _
  rw [analyticOrderAt_comp_of_deriv_ne_zero (g := fun z ↦ p.2+z) (analyticAt_const.add analyticAt_id) hd,add_zero]
  rfl

theorem orderAlong_axis (h : IsPlaneEquation s φ F 0) :
    L.orderAlong s (fun z ↦ φ (0,z)) = verticalOrder F (0,0) :=
  h.orderAlong_eq (analyticAt_const.prod analyticAt_id) rfl

theorem exists_centered {m : ℕ} (h : IsPlaneEquation s φ F 0)
    (hv : verticalOrder F (0,0) = ↑(m+1 : ℕ)) :
    ∃ (ψ : ℂ × ℂ → X) (G : ℂ × ℂ → ℂ), ψ 0 = φ 0 ∧
      IsPlaneEquation s ψ G 0 ∧ IsVerticallyCentered G m := by
  obtain ⟨u,hu,h0,hv'⟩ := exists_verticallyCentered h.analytic hv
  have hd := PointBlowup.isLocalDiffeomorphAt_verticalTranslation hu
  have he : ((0 : ℂ × ℂ).1,u (0 : ℂ × ℂ).1 + (0 : ℂ × ℂ).2) = (0 : ℂ × ℂ) := by
    simp [h0,Prod.ext_iff]
  exact ⟨φ ∘ (fun p ↦ (p.1,u p.1+p.2)),_,congrArg φ he,h.precomp hd he,hv'⟩

theorem exists_contact_of_not_smooth {m : ℕ} (h : IsPlaneEquation s φ F 0)
    (hc : IsVerticallyCentered F m) (hn : ¬ HasSmoothSupportAt s (φ 0)) :
    ∃ j < m, verticalContact F j ≠ ⊤ := by
  rcases hc.exists_contact_or_power with he|⟨U,hU,hne,he⟩
  · exact he
  exfalso
  apply hn
  apply h.hasSmoothSupportAt
  filter_upwards [he,hU.continuousAt.eventually_ne hne] with q hq hu
  simp [hq,hu]

end IsPlaneEquation

end LineCocycle

end ComplexGeometry
