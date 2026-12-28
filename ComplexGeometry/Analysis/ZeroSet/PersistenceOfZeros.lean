module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Persistence of zeros on a distinguished line

The projection of the zero set contains a neighbourhood of the parameter
origin if the central slice has a zero of finite order there. The other
zeros need not be simple and no continuous choice of a root is made.
-/

public section

open Filter Metric Set
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A zero of finite order in one variable survives small parameter changes. -/
theorem eventually_exists_zero_snd_of_nonzero_germ {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h0 : f 0 = 0) (h : ¬ (fun z : ℂ ↦ f (0, z)) =ᶠ[𝓝 0] 0)
    {U : Set (E × ℂ)} (hU : U ∈ 𝓝 0) :
    ∀ᶠ w in 𝓝 (0 : E), ∃ z : ℂ, (w, z) ∈ U ∧ f (w, z) = 0 := by
  have hslice : AnalyticAt ℂ (fun z : ℂ ↦ f (0, z)) 0 := by
    exact hf.comp₂ analyticAt_const analyticAt_id
  have hnz : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → f (0, z) ≠ 0 := by
    have hn := hslice.eventually_eq_zero_or_eventually_ne_zero.resolve_left h
    simpa only [mem_compl_iff, mem_singleton_iff] using (eventually_nhdsWithin_iff.mp hn)
  have hnear : ∀ᶠ p in 𝓝 (0 : E × ℂ), p ∈ U ∧ AnalyticAt ℂ f p :=
    Filter.Eventually.and hU hf.eventually_analyticAt
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp hnz
  let r := min R ρ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := by dsimp [r]; linarith [min_le_left R ρ]
  have hrρ : r < ρ := by dsimp [r]; linarith [min_le_right R ρ]
  have hprod {w : E} {z : ℂ} (hw : ‖w‖ < r) (hz : ‖z‖ ≤ r) :
      (w, z) ∈ Metric.ball (0 : E × ℂ) R := by
    simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt (hw.trans hrR) (hz.trans_lt hrR)
  let O : Set (ℂ × E) := {p | (p.2, p.1) ∈ Metric.ball (0 : E × ℂ) R ∧
    ‖f (p.2, 0)‖ < ‖f (p.2, p.1)‖}
  have hO : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hp0 : (p.2, 0) ∈ Metric.ball (0 : E × ℂ) R := by
      have hp' := hp.1
      simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, norm_zero, max_lt_iff] at hp' ⊢
      exact ⟨hp'.1, hR⟩
    have ha : ContinuousAt f (p.2, p.1) := (hRsub hp.1).2.continuousAt
    have hb : ContinuousAt f (p.2, 0) := (hRsub hp0).2.continuousAt
    have hswap : ContinuousAt (fun q : ℂ × E ↦ (q.2, q.1)) p :=
      continuousAt_snd.prodMk continuousAt_fst
    have hfirst : ContinuousAt (fun q : ℂ × E ↦ (q.2, (0 : ℂ))) p :=
      continuousAt_snd.prodMk continuousAt_const
    have hca : ContinuousAt (fun q : ℂ × E ↦ f (q.2, q.1)) p := ha.comp' (f := fun q : ℂ × E ↦ (q.2, q.1)) hswap
    have hcb : ContinuousAt (fun q : ℂ × E ↦ f (q.2, 0)) p := hb.comp' (f := fun q : ℂ × E ↦ (q.2, (0 : ℂ))) hfirst
    have hlt : ∀ᶠ q : ℂ × E in 𝓝 p, ‖f (q.2, 0)‖ < ‖f (q.2, q.1)‖ :=
      hcb.norm.eventually_lt hca.norm hp.2
    exact inter_mem (hswap.preimage_mem_nhds (isOpen_ball.mem_nhds hp.1)) hlt
  have hcircle : Metric.sphere (0 : ℂ) r ×ˢ ({0} : Set E) ⊆ O := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hw' : w = 0 := hw
    subst w
    have hznorm : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z ≠ 0 := by intro hz0; simp [hz0] at hznorm; linarith
    have hzn : f (0, z) ≠ 0 := hρsub (by simpa [Metric.mem_ball, dist_zero_right, hznorm] using hrρ) hz0
    refine ⟨hprod (by simpa using hr) (le_of_eq hznorm), ?_⟩
    change f (0, 0) = 0 at h0
    simpa only [h0, norm_zero] using norm_pos_iff.mpr hzn
  obtain ⟨A, V, hA, hV, hAs, hVs, hAV⟩ :=
    generalized_tube_lemma (isCompact_sphere (0 : ℂ) r) isCompact_singleton hO hcircle
  have hV0 : (0 : E) ∈ V := hVs rfl
  filter_upwards [hV.mem_nhds hV0, Metric.ball_mem_nhds (0 : E) hr] with w hw hwball
  have hwr : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hwball
  have hineq : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f (w, 0)‖ < ‖f (w, z)‖ := by
    intro z hz
    have hp : (z, w) ∈ O := hAV ⟨hAs hz, hw⟩
    exact hp.2
  have hgood : ∀ z ∈ Metric.closedBall (0 : ℂ) r, (w, z) ∈ U ∧ AnalyticAt ℂ f (w, z) := by
    intro z hz
    apply hRsub (hprod hwr ?_)
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hzero : ∃ z ∈ Metric.closedBall (0 : ℂ) r, f (w, z) = 0 := by
    by_contra hn
    have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) r, f (w, z) ≠ 0 := by
      intro z hz he
      exact hn ⟨z, hz, he⟩
    let g : ℂ → ℂ := fun z ↦ f (w, z)
    have han : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) r) := by
      intro z hz
      exact (hgood z hz).2.comp₂ analyticAt_const analyticAt_id
    have hdc : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) r) := by
      refine ⟨han.differentiableOn.mono Metric.ball_subset_closedBall, ?_⟩
      rw [closure_ball (0 : ℂ) hr.ne']
      exact han.continuousOn
    have hdcinv := hdc.inv (by
      intro z hz
      apply hne z
      simpa [closure_ball (0 : ℂ) hr.ne'] using hz)
    obtain ⟨z, hzfront, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
      (Metric.isBounded_ball : Bornology.IsBounded (Metric.ball (0 : ℂ) r))
      ⟨0, Metric.mem_ball_self hr⟩ hdcinv
    have hzs : z ∈ Metric.sphere (0 : ℂ) r := Metric.frontier_ball_subset_sphere hzfront
    have hmax0 := hmax (subset_closure (Metric.mem_ball_self hr))
    have hstrict := hineq z hzs
    have hpos : 0 < ‖f (w, 0)‖ := norm_pos_iff.mpr (hne 0 (Metric.mem_closedBall_self hr.le))
    have hposz : 0 < ‖f (w, z)‖ := hpos.trans hstrict
    have hinv : ‖(g z)⁻¹‖ < ‖(g 0)⁻¹‖ := by
      simp only [norm_inv]
      exact (inv_lt_inv₀ hposz hpos).mpr hstrict
    exact (not_lt_of_ge hmax0) hinv
  obtain ⟨z, hz, hfz⟩ := hzero
  exact ⟨z, (hgood z hz).1, hfz⟩

end ComplexGeometry
