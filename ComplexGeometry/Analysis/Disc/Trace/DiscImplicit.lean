module

import ComplexGeometry.Analysis.Preparation.WeierstrassPreparation
public import ComplexGeometry.Analysis.Disc.Trace.ArgumentPrinciple
import ComplexGeometry.Analysis.Disc.Root.DiscStability

/-!
# An implicit function as the trace on discs of degree one
-/

@[expose] public noncomputable section

open Filter Set Metric Complex Real
open scoped Topology

namespace ComplexGeometry

theorem IsWeierstrassDisc.trace_id_of_degree_one {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (h : IsWeierstrassDisc f c r) (he : h.degree = 1) :
    ∀ z ∈ closedBall c r, f z = 0 ↔ z = discTrace f id c r := by
  have hn : h.zeros.Nonempty := by
    by_contra! h0
    simp [IsWeierstrassDisc.degree,h0] at he
  have hc := le_antisymm (h.card_le_degree.trans he.le) (Finset.card_pos.mpr hn)
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hc
  simp only [IsWeierstrassDisc.degree,hw,Finset.sum_singleton] at he
  intro z hz
  rw [h.trace_eq_sum (fun _ _ ↦ analyticAt_id),hw,Finset.sum_singleton,he]
  simpa [hw,hz] using (h.mem_zeros (z := z)).symm

/-- Solve a scalar analytic equation on a product, locally at a simple
vertical zero. The solution is unique on a whole neighborhood. -/
theorem exists_analytic_graph_of_order_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {F : E × ℂ → ℂ} {a : E} {c : ℂ}
    (hF : AnalyticAt ℂ F (a,c)) (ho : analyticOrderAt (fun z ↦ F (a,z)) c = 1) :
    ∃ φ : E → ℂ, AnalyticAt ℂ φ a ∧ φ a = c ∧
      (∀ᶠ p in 𝓝 (a,c), F p = 0 ↔ p.2 = φ p.1) ∧
      ∀ᶠ x in 𝓝 a, F (x,φ x) = 0 := by
  obtain ⟨r,h,ha,hi,_⟩ := exists_weierstrassDisc hF (by simp [ho])
    (Y := fun _ ↦ True) (by simp)
  have hd : h.degree = 1 := by
    rw [h.degree_eq_order hi]
    simp [analyticOrderNatAt,ho]
  let φ := fun x ↦ discTrace (fun z ↦ F (x,z)) id c r
  have han : AnalyticAt ℂ φ a :=
    analyticAt_discTrace (F := F) (G := Prod.snd) (a := a) (c := c) h.pos
      (fun z hz ↦ ha z (sphere_subset_closedBall hz)) h.boundary
      (fun _ _ ↦ analyticAt_snd)
  have he : ∀ᶠ p in 𝓝 (a,c), F p = 0 ↔ p.2 = φ p.1 := by
    filter_upwards [prod_mem_nhds (h.eventually_degree_eq ha) (closedBall_mem_nhds c h.pos)]
      with p hp
    obtain ⟨hx,hh⟩ := hp.1
    exact hx.trace_id_of_degree_one (hh.trans hd) p.2 hp.2
  have hz : F (a,c) = 0 := by
    by_contra hn
    exact one_ne_zero (ho.symm.trans (analyticOrderAt_eq_zero.mpr (Or.inr hn)))
  have hv : φ a = c := (he.self_of_nhds.mp hz).symm
  refine ⟨φ,han,hv,he,?_⟩
  have ht : Tendsto (fun x ↦ (x,φ x)) (𝓝 a) (𝓝 (a,c)) := by
    rw [← hv]
    exact continuousAt_id.prodMk_nhds han.continuousAt
  exact (ht.eventually he).mono fun _ h' ↦ h'.mpr rfl

end ComplexGeometry
