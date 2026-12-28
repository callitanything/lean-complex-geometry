module

public import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.Divisor.Arc.ArcOrder
public import ComplexGeometry.Manifold.Germ.AnalyticChart
public import ComplexGeometry.Analysis.ZeroSet.LineZeros

/-!
# Detecting a nonzero section on a disc through any given point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι}
  {s : L.sections} {c : ℂ → X}

theorem orderAlong_eq_top (hc : ContinuousAt c 0) :
    L.orderAlong s c = ⊤ ↔ ∀ᶠ z in 𝓝 0, s.val (c z) = 0 := by
  rw [orderAlong, curveOrderAt_eq_top]
  apply eventually_congr
  filter_upwards [hc.eventually ((L.domain _).isOpen.mem_nhds (L.mem_domain (c 0)))] with z hz
  exact L.coeff_eq_zero_iff s.val hz

open Metric

/-- The arc is taken along a complex line in a chart. -/
theorem exists_orderAlong_ne_top [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
    [PreconnectedSpace X] (hs : s ≠ 0) (x : X) :
    ∃ c : ℂ → X, c 0 = x ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ c 0 ∧ L.orderAlong s c ≠ ⊤ := by
  let e := chartAt E x
  let f := L.coeff s.val (L.indexAt x)
  have hx : x ∈ e.source := mem_chart_source E x
  have ha : AnalyticAt ℂ (f ∘ e.symm) (e x) :=
    (analyticAt_symm_chart_iff x hx).mpr (L.mem_sections_iff_at_index.mp s.property x)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  have he := (e.continuousAt hx).eventually (ball_mem_nhds (e x) hr)
  have hn := mem_closure_iff_frequently.mp (dense_nonzero hs x)
  have hu : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ y ∈ L.domain (L.indexAt x) :=
    inter_mem (e.open_source.mem_nhds hx) ((L.domain _).isOpen.mem_nhds (L.mem_domain x))
  obtain ⟨y,hy,hyb,hye,hyl⟩ := (hn.and_eventually (he.and hu)).exists
  have hny : (f ∘ e.symm) (e y) ≠ 0 := by
    rw [comp_apply, e.left_inv hye]
    exact (L.coeff_eq_zero_iff s.val hyl).not.mpr hy
  let l : ℂ → E := fun z ↦ e x + z • (e y - e x)
  have h0 : l 0 = e x := by simp [l]
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ l 0 :=
    contMDiffAt_const.add (contMDiffAt_id.smul contMDiffAt_const)
  refine ⟨e.symm ∘ l, by simp only [comp_apply, h0, e.left_inv hx],
    (contMDiffOn_chart_symm.contMDiffAt
      (e.open_target.mem_nhds (h0.symm ▸ e.map_source hx))).comp 0 hc, ?_⟩
  intro ht
  rw [orderAlong, comp_apply, h0, e.left_inv hx, curveOrderAt_eq_top] at ht
  have hn' := eventually_ne_zero_on_line (f := f ∘ e.symm) (fun _ h ↦ hb h) hyb hny
  exact (hn'.and (ht.filter_mono nhdsWithin_le_nhds)).exists.elim fun _ h ↦ h.1 h.2

end LineCocycle

end ComplexGeometry
