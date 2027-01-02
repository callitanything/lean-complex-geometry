module

import ComplexGeometry.Analysis.Disc.Trace.DiscTraceBound
public import Mathlib.Analysis.Complex.AbsMax
public import ComplexGeometry.Analysis.Disc.Trace.DiscZeros
import ComplexGeometry.Analysis.Disc.Root.DiscStability

/-!
# A local maximum on a hypersurface with an isolated vertical slice
-/

public section

open Filter Function Set Metric
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A holomorphic function bounded by one on a hypersurface is constant
there near a point where it takes the value one. -/
theorem eventually_eq_one_of_isolated_slice {a : E} {c : ℂ} {F G : E × ℂ → ℂ}
    (hF : AnalyticAt ℂ F (a, c)) (hG : AnalyticAt ℂ G (a, c))
    (h₀ : F (a, c) = 0) (hi : ∀ᶠ z in 𝓝[≠] c, F (a, z) ≠ 0)
    (he : G (a, c) = 1) (hm : ∀ᶠ q in 𝓝 (a, c), F q = 0 → ‖G q‖ ≤ 1) :
    ∀ᶠ q in 𝓝 (a, c), F q = 0 → G q = 1 := by
  have hevent : ∀ᶠ q in 𝓝 (a, c),
      AnalyticAt ℂ F q ∧ AnalyticAt ℂ G q ∧
      (F q = 0 → ‖G q‖ ≤ 1) ∧ (q.2 ≠ c → F (a, q.2) ≠ 0) := by
    refine hF.eventually_analyticAt.and (hG.eventually_analyticAt.and (hm.and ?_))
    exact (show Tendsto Prod.snd (𝓝 (a,c)) (𝓝 c) from continuousAt_snd).eventually
      (eventually_nhdsWithin_iff.mp hi)
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp hevent
  rw [← closedBall_prod_same] at hsub
  have ha := mem_closedBall_self (x := a) hr.le
  have hA (z) (hz : z ∈ closedBall c r) : AnalyticAt ℂ F (a,z) := (hsub ⟨ha,hz⟩).1
  have hu (z) (hz : z ∈ closedBall c r) (hf : F (a,z) = 0) : z = c :=
    of_not_not fun hn ↦ (hsub (show (a,z) ∈ closedBall a r ×ˢ closedBall c r from ⟨ha,hz⟩)).2.2.2 hn hf
  have H : IsWeierstrassDisc (fun z ↦ F (a,z)) c r := by
    refine ⟨hr, fun z hz ↦ (hA z hz).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,
      fun z hz hf ↦ ?_⟩
    exact sphere_disjoint_ball.ne_of_mem hz (mem_ball_self hr)
      (hu z (sphere_subset_closedBall hz) hf)
  let T : E → ℂ := fun x ↦ discTrace (fun z ↦ F (x,z)) (fun z ↦ G (x,z)) c r
  have hT : AnalyticAt ℂ T a := analyticAt_discTrace hr
    (fun z hz ↦ hA z (sphere_subset_closedBall hz)) H.boundary
    (fun z hz ↦ (hsub ⟨ha, sphere_subset_closedBall hz⟩).2.1)
  have hGx (x : E) (hx : x ∈ closedBall a r) :
      AnalyticOnNhd ℂ (fun z ↦ G (x,z)) (closedBall c r) := by
    intro z hz
    exact ((hsub ⟨hx,hz⟩).2.1).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hbound (x : E) (hx : x ∈ closedBall a r)
      (H' : IsWeierstrassDisc (fun z ↦ F (x,z)) c r) :
      ∀ z ∈ H'.zeros, ‖G (x,z)‖ ≤ 1 := by
    intro z hz
    exact (hsub ⟨hx, (H'.mem_zeros.mp hz).1⟩).2.2.1 (H'.mem_zeros.mp hz).2
  have hcentral : ∀ z ∈ H.zeros, ‖G (a,z)‖ ≤ 1 := by
    intro z hz
    rw [hu z (H.mem_zeros.mp hz).1 (H.mem_zeros.mp hz).2]
    exact (hsub ⟨ha, mem_closedBall_self hr.le⟩).2.2.1 h₀
  have hTa : T a = (H.degree : ℂ) := by
    apply (H.trace_eq_degree_iff (hGx a ha) hcentral).mpr
    intro z hz
    rw [hu z (H.mem_zeros.mp hz).1 (H.mem_zeros.mp hz).2, he]
  have hnear : ∀ᶠ x in 𝓝 a, ∃ H' : IsWeierstrassDisc (fun z ↦ F (x,z)) c r,
      x ∈ closedBall a r ∧ H'.degree = H.degree := by
    filter_upwards [H.eventually_degree_eq hA, closedBall_mem_nhds a hr] with x hx hx'
    obtain ⟨H', heq⟩ := hx
    exact ⟨H', hx', heq⟩
  have hmax : IsLocalMax (norm ∘ T) a := by
    filter_upwards [hnear] with x hx
    obtain ⟨H', hx, hdeg⟩ := hx
    have hh := H'.norm_trace_le_degree (hGx x hx) (hbound x hx H')
    simpa only [Function.comp_apply, hTa, Complex.norm_natCast, hdeg] using hh
  have hconst : ∀ᶠ x in 𝓝 a, T x = (H.degree : ℂ) := by
    filter_upwards [Complex.eventually_eq_of_isLocalMax_norm
      (hT.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt) hmax] with x hx
    simpa only [hTa] using hx
  have hprod := prod_mem_nhds (hnear.and hconst) (closedBall_mem_nhds c hr)
  filter_upwards [hprod] with q hq hf
  obtain ⟨H', hx, hdeg⟩ := hq.1.1
  have htrace : discTrace (fun z ↦ F (q.1,z)) (fun z ↦ G (q.1,z)) c r =
      (H'.degree : ℂ) := by
    change T q.1 = _
    simpa only [hdeg] using hq.1.2
  exact (H'.trace_eq_degree_iff (hGx q.1 hx) (hbound q.1 hx H')).mp htrace q.2
    (H'.mem_zeros.mpr ⟨hq.2, hf⟩)

end ComplexGeometry
