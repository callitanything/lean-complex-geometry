module

public import ComplexGeometry.Analysis.PlaneCurve.VerticalOrder
import ComplexGeometry.Analysis.Cauchy.ParameterDivision

/-!
# Vanishing on the horizontal axis with multiplicity
-/

@[expose] public noncomputable section

open Filter Set Metric Complex Real
open scoped Topology

namespace ComplexGeometry

variable {F G : ℂ × ℂ → ℂ} {a : ℂ × ℂ} {m j : ℕ}

theorem verticalOrder_mul_snd {x : ℂ} (hG : AnalyticAt ℂ G (x,0))
    (he : ∀ᶠ p in 𝓝 (x,0), F p = G p * p.2) :
    verticalOrder F (x,0) = verticalOrder G (x,0) + 1 := by
  have he' : (fun z ↦ F (x,z)) =ᶠ[𝓝 0] (fun z ↦ G (x,z)) * id :=
    (show Tendsto (fun z : ℂ ↦ (x,z)) (𝓝 0) (𝓝 (x,0)) from
      continuousAt_const.prodMk_nhds continuousAt_id).eventually he
  exact (analyticOrderAt_congr he').trans
    ((analyticOrderAt_mul (analyticAt_verticalSlice hG) analyticAt_id).trans
      (congrArg (verticalOrder G (x,0) + ·) analyticOrderAt_id))

/-- Divide by the second coordinate, with control of the order on
every nearby vertical slice. -/
theorem exists_verticalFactor (h : AnalyticAt ℂ F (0,0))
    (hv : ∀ᶠ x in 𝓝 (0 : ℂ), F (x,0) = 0) :
    ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (0,0) ∧
      (∀ᶠ p in 𝓝 (0,0), F p = G p * p.2) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), verticalOrder F (x,0) = verticalOrder G (x,0) + 1 := by
  let G := fun p : ℂ × ℂ ↦ dslope (fun z ↦ F (p.1,z)) 0 p.2
  have ha : AnalyticAt ℂ G (0,0) := analyticAt_dslope_snd h
  have he : ∀ᶠ p in 𝓝 (0,0), F p = G p * p.2 := by
    filter_upwards [continuousAt_fst.eventually hv] with p hp
    simpa [G,smul_eq_mul,hp,mul_comm] using
      (sub_smul_dslope (fun z ↦ F (p.1,z)) 0 p.2).symm
  refine ⟨G,ha,he,?_⟩
  have ht : Tendsto (fun x : ℂ ↦ (x,(0 : ℂ))) (𝓝 0) (𝓝 (0,0)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [ht.eventually ha.eventually_analyticAt,
    ht.eventually (eventually_eventually_nhds.mpr he)] with x hx hh
  exact verticalOrder_mul_snd hx hh

/-- The order along one fixed direction detects a pure multiple of
the horizontal axis if it is maintained at every nearby point of it. -/
theorem exists_verticalFactor_pow (h : AnalyticAt ℂ F (0,0))
    (hm : verticalOrder F (0,0) = m)
    (hv : ∀ᶠ x in 𝓝 (0 : ℂ), m ≤ verticalOrder F (x,0)) :
    ∃ U : ℂ × ℂ → ℂ, AnalyticAt ℂ U (0,0) ∧ U (0,0) ≠ 0 ∧
      ∀ᶠ p in 𝓝 (0,0), F p = U p * p.2^m := by
  induction m generalizing F with
  | zero =>
    refine ⟨F,h,(analyticAt_verticalSlice h).analyticOrderAt_eq_zero.mp hm, by simp⟩
  | succ m ih =>
    have ht : Tendsto (fun x : ℂ ↦ (x,(0 : ℂ))) (𝓝 0) (𝓝 (0,0)) :=
      continuousAt_id.prodMk_nhds continuousAt_const
    have hz : ∀ᶠ x in 𝓝 (0 : ℂ), F (x,0) = 0 := by
      filter_upwards [ht.eventually h.eventually_analyticAt, hv] with x hx ho
      simpa [verticalDeriv] using (le_verticalOrder_iff hx).mp ho 0 (Nat.succ_pos _)
    obtain ⟨G,hG,he,ho⟩ := exists_verticalFactor h hz
    rw [ho.self_of_nhds,Nat.cast_succ] at hm
    have hr := ENat.add_left_injective_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤) hm
    have hg : ∀ᶠ x in 𝓝 (0 : ℂ), m ≤ verticalOrder G (x,0) := by
      filter_upwards [ho,hv] with x hh hx
      rwa [hh,Nat.cast_succ,ENat.add_le_add_iff_right (by simp)] at hx
    obtain ⟨U,hU,hn,hu⟩ := ih hG hr hg
    refine ⟨U,hU,hn,?_⟩
    filter_upwards [he,hu] with p hp hh
    rw [hp,hh,pow_succ,mul_assoc]

end ComplexGeometry
