module

import ComplexGeometry.Analysis.Disc.Trace.DiscImplicit
import ComplexGeometry.Analysis.PlaneCurve.VerticalFactor
public import ComplexGeometry.Analysis.PlaneCurve.VerticalOrder

/-!
# A distinguished axis for a plane equation of positive vertical order
-/

@[expose] public noncomputable section

open Filter Set Metric Complex Real
open scoped Topology

namespace ComplexGeometry

variable {F G : ℂ × ℂ → ℂ} {a : ℂ × ℂ} {m j : ℕ}

/-- For a vertical zero of order `m+1`, center the last derivative
that still vanishes. No hypothesis of reducedness is imposed. -/
structure IsVerticallyCentered (F : ℂ × ℂ → ℂ) (m : ℕ) : Prop where
  analytic : AnalyticAt ℂ F (0,0)
  order : verticalOrder F (0,0) = ↑(m+1 : ℕ)
  axis : ∀ᶠ x in 𝓝 (0 : ℂ), verticalDeriv m F (x,0) = 0

/-- Order on the horizontal axis, after differentiating vertically. -/
def verticalContact (F : ℂ × ℂ → ℂ) (j : ℕ) : ℕ∞ :=
  analyticOrderAt (fun x ↦ verticalDeriv j F (x,0)) 0

theorem verticalOrder_verticalDeriv (h : AnalyticAt ℂ F a)
    (ho : verticalOrder F a = ↑(m+1 : ℕ)) :
    verticalOrder (verticalDeriv m F) a = 1 := by
  have h' := (verticalOrder_eq_iff h).mp ho
  have h0 : verticalDeriv m F a = 0 := h'.1 m (by simp)
  refine (analyticAt_verticalSlice (analyticAt_verticalDeriv h m)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    h0 ?_
  simpa [verticalDeriv, iteratedDeriv_succ] using h'.2

/-- A triangular change of variables moves the simple zero of the
last vanishing derivative to the horizontal axis. -/
theorem exists_verticallyCentered (h : AnalyticAt ℂ F (0,0))
    (ho : verticalOrder F (0,0) = ↑(m+1 : ℕ)) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧
      IsVerticallyCentered (fun p ↦ F (p.1,φ p.1+p.2)) m := by
  obtain ⟨φ,ha,hz,_,he⟩ := exists_analytic_graph_of_order_one
    (analyticAt_verticalDeriv h m) (verticalOrder_verticalDeriv h ho)
  refine ⟨φ,ha,hz,h.comp_of_eq (analyticAt_fst.prod
    ((ha.comp_of_eq analyticAt_fst rfl).add analyticAt_snd)) (by simp [hz]),?_,?_⟩
  · simpa [verticalOrder,hz] using ho
  · filter_upwards [he] with x hx
    simpa only [verticalDeriv_shift,add_zero] using hx

namespace IsVerticallyCentered

theorem exists_factor (h : IsVerticallyCentered F m) :
    ∃ U : ℂ × ℂ → ℂ, AnalyticAt ℂ U (0,0) ∧ U (0,0) ≠ 0 ∧
      ∀ᶠ p in 𝓝 (0,0), verticalDeriv m F p = U p * p.2 := by
  have hv := analyticAt_verticalDeriv h.analytic m
  exact exists_verticalFactor_pow (m := 1) hv
    (by simpa using verticalOrder_verticalDeriv h.analytic h.order)
    (by
      have ht : Tendsto (fun x : ℂ ↦ (x,(0 : ℂ))) (𝓝 0) (𝓝 (0,0)) :=
        continuousAt_id.prodMk_nhds continuousAt_const
      filter_upwards [ht.eventually hv.eventually_analyticAt,h.axis] with x hx he
      apply (le_verticalOrder_iff hx).mpr
      intro j hj
      have hj' : j = 0 := by omega
      simpa only [hj', verticalDeriv,iteratedDeriv_zero] using he)
    |>.imp fun _ H ↦ by simpa using H

theorem exists_contact_or_power (h : IsVerticallyCentered F m) :
    (∃ j < m, verticalContact F j ≠ ⊤) ∨
      ∃ U : ℂ × ℂ → ℂ, AnalyticAt ℂ U (0,0) ∧ U (0,0) ≠ 0 ∧
        ∀ᶠ p in 𝓝 (0,0), F p = U p * p.2^(m+1) := by
  by_cases hn : ∃ j < m, verticalContact F j ≠ ⊤
  · exact Or.inl hn
  push Not at hn
  right
  apply exists_verticalFactor_pow h.analytic h.order
  have ht : Tendsto (fun x : ℂ ↦ (x,(0 : ℂ))) (𝓝 0) (𝓝 (0,0)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have hz : ∀ᶠ x in 𝓝 (0 : ℂ), ∀ j ∈ Finset.range m, verticalDeriv j F (x,0) = 0 :=
    (Finset.eventually_all _).mpr fun j hj ↦ analyticOrderAt_eq_top.mp
      (hn j (Finset.mem_range.mp hj))
  filter_upwards [ht.eventually h.analytic.eventually_analyticAt,hz,h.axis] with x hx hh ha
  apply (le_verticalOrder_iff hx).mpr
  intro j hj
  rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|hj
  · exact ha
  · exact hh _ (Finset.mem_range.mpr hj)

theorem eventually_verticalOrder_lt (h : IsVerticallyCentered F m)
    (hj : j < m) (hc : verticalContact F j ≠ ⊤) :
    ∀ᶠ p in 𝓝[≠] ((0,0) : ℂ × ℂ), verticalOrder F p < ↑(m+1 : ℕ) := by
  have ha : AnalyticAt ℂ (fun x ↦ verticalDeriv j F (x,0)) 0 :=
    (analyticAt_verticalDeriv h.analytic j).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hi := ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (mt analyticOrderAt_eq_top.mpr hc)
  obtain ⟨U,hU,hn,he⟩ := h.exists_factor
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [he,hU.continuousAt.eventually_ne hn,h.analytic.eventually_analyticAt,
    continuousAt_fst.eventually (eventually_nhdsWithin_iff.mp hi)] with p hp hu hv hi' hne
  by_contra! hle
  have hd := (le_verticalOrder_iff hv).mp hle
  have hz : p.2 = 0 := (mul_eq_zero.mp (hp.symm.trans (hd m (by simp)))).resolve_left hu
  have hx : p.1 = 0 := by
    by_contra hn'
    apply hi' hn'
    simpa only [← hz] using hd j (by omega)
  exact hne (Prod.ext hx hz)

end IsVerticallyCentered

end ComplexGeometry
