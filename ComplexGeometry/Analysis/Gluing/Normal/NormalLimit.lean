module

public import CompactSections
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Limits of bounded holomorphic families on a coordinate patch

An ultrafilter lets all the patches use the same notion of limit.
Convergence at a moving point is useful on overlaps, where a fixed
coordinate in one chart can move with the parameter in another chart.
-/

public section

open Filter Set
open scoped Topology

namespace ComplexGeometry

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]

theorem exists_analytic_limit_of_bounded (l : Ultrafilter ι)
    {U : Set E} (hU : IsOpen U) (f : ι → E → ℂ) {C : ℝ}
    (hf : ∀ᶠ i in (l : Filter ι), DifferentiableOn ℂ (f i) U ∧
      ∀ x ∈ U, ‖f i x‖ ≤ C) :
    ∃ g : E → ℂ, AnalyticOnNhd ℂ g U ∧
      ∀ x ∈ U, Tendsto (fun p : ι × E ↦ f p.1 p.2)
        ((l : Filter ι) ×ˢ 𝓝 x) (𝓝 (g x)) := by
  classical
  let good : ι → Prop := fun i ↦ DifferentiableOn ℂ (f i) U ∧ ∀ x ∈ U, ‖f i x‖ ≤ C
  let F : ι → E → ℂ := fun i ↦ if good i then f i else 0
  have hFeq : ∀ᶠ i in (l : Filter ι), F i = f i := by
    filter_upwards [hf] with i hi
    have hi' : good i := hi
    exact ite_eq_left hi'
  have hdiff : ∀ i, DifferentiableOn ℂ (F i) U := by
    intro i
    by_cases hi : good i
    · simpa [F, hi] using hi.1
    · simp [F, hi]
  have hbound : ∀ i x, x ∈ U → ‖F i x‖ ≤ max C 0 := by
    intro i x hx
    by_cases hi : good i
    · exact (by simpa [F, hi] using (hi.2 x hx).trans (le_max_left C 0))
    · simp [F, hi]
  have hpoint (x : E) : ∃ z : ℂ, x ∈ U → Tendsto (fun i ↦ F i x) (l : Filter ι) (𝓝 z) := by
    by_cases hx : x ∈ U
    · have hb : ((l.map (fun i ↦ F i x) : Ultrafilter ℂ) : Filter ℂ) ≤
          𝓟 (Metric.closedBall 0 (max C 0)) := by
        rw [le_principal_iff]
        change ∀ᶠ i in (l : Filter ι), F i x ∈ Metric.closedBall 0 (max C 0)
        filter_upwards with i
        simpa [Metric.mem_closedBall, dist_zero_right] using hbound i x hx
      obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) (max C 0)).ultrafilter_le_nhds _ hb
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨0, fun hx' ↦ (hx hx').elim⟩
  choose g hg using hpoint
  have hequi (x : E) (hx : x ∈ U) : EquicontinuousAt F x := by
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hx
    exact CompactSections.equicontinuousAt_of_ball_bound F x hr
      (fun i ↦ (hdiff i).mono hrU) (fun i y hy ↦ hbound i y (hrU hy))
  have hcont : ContinuousOn g U := by
    intro x hx
    exact Filter.Tendsto.continuousWithinAt_of_equicontinuousWithinAt
      (fun y hy ↦ hg y hy) (hg x hx) ((hequi x hx).equicontinuousWithinAt U)
  have hmove (x : E) (hx : x ∈ U) :
      Tendsto (fun p : ι × E ↦ F p.1 p.2) ((l : Filter ι) ×ˢ 𝓝 x) (𝓝 (g x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hs := (Metric.equicontinuousAt_iff_right.mp (hequi x hx)) (ε / 2) (half_pos hε)
    have ht := (Metric.tendsto_nhds.mp (hg x hx)) (ε / 2) (half_pos hε)
    filter_upwards [ht.prod_mk hs] with ⟨i, y⟩ hi
    have hiy := hi.2 i
    rw [dist_comm (F i x) (F i y)] at hiy
    exact lt_of_le_of_lt (dist_triangle _ (F i x) _) (by linarith [hi.1])
  have hlocal : TendstoLocallyUniformlyOn F g (l : Filter ι) U := by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε hε x hx
    have hgx := Metric.tendsto_nhds.mp (hcont.continuousAt (hU.mem_nhds hx)) (ε / 3) (by positivity)
    have hs := (Metric.equicontinuousAt_iff_right.mp (hequi x hx)) (ε / 3) (by positivity)
    have ht := Metric.tendsto_nhds.mp (hg x hx) (ε / 3) (by positivity)
    refine ⟨{y | dist (g y) (g x) < ε / 3 ∧ ∀ i, dist (F i x) (F i y) < ε / 3},
      nhdsWithin_le_nhds (inter_mem hgx hs), ?_⟩
    filter_upwards [ht] with i hi y hy
    have htri := dist_triangle (g y) (g x) (F i y)
    have htri' := dist_triangle (g x) (F i x) (F i y)
    rw [dist_comm (F i x) (g x)] at hi
    linarith [hy.1, hy.2 i]
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    apply hcont.analyticAt_of_lineDifferentiableAt (hU.mem_nhds hx)
    intro y hy v
    let L : ℂ → E := fun z ↦ y + z • v
    have hL : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    have hLU : IsOpen (L ⁻¹' U) := hU.preimage hL
    have hzero : (0 : ℂ) ∈ L ⁻¹' U := by simpa [L] using hy
    have hlim := hlocal.comp L (mapsTo_preimage L U) hL.continuousOn
    have hder : ∀ᶠ i in (l : Filter ι), DifferentiableOn ℂ (F i ∘ L) (L ⁻¹' U) := by
      filter_upwards with i z hz
      exact ((hdiff i).differentiableAt (hU.mem_nhds hz)).comp z
        ((differentiableAt_id.smul_const v).const_add y) |>.differentiableWithinAt
    have hres := hlim.differentiableOn hder hLU
    exact hres.differentiableAt (hLU.mem_nhds hzero)
  · intro x hx
    exact (hmove x hx).congr' (by
      filter_upwards [hFeq.prod_mk (Filter.Eventually.of_forall fun _ : E ↦ True.intro)] with p hp
      rw [hp.1])

end ComplexGeometry
