module

import ComplexGeometry.Analysis.Preparation.WeierstrassPreparation
public import ComplexGeometry.Analysis.Disc.Trace.DiscZeros
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import ComplexGeometry.Analysis.Disc.Root.DiscStability
import ComplexGeometry.Analysis.Preparation.PolynomialOrder

/-!
# Uniqueness of analytic division by a germ regular in the last variable
-/

public section

open Filter Metric Polynomial Set
open scoped Topology

namespace ComplexGeometry

theorem IsWeierstrassDisc.eq_zero_of_eval_eq_mul {f q : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (h : IsWeierstrassDisc f c r) {R : ℂ[X]} (hr : R.degree < (h.degree : WithBot ℕ))
    (hq : AnalyticOnNhd ℂ q (closedBall c r))
    (he : ∀ z ∈ closedBall c r, R.eval z = q z * f z) :
    R = 0 ∧ ∀ z ∈ closedBall c r, q z = 0 := by
  have hR : R = 0 := by
    by_contra hn
    apply ((natDegree_lt_iff_degree_lt hn).mpr hr).not_ge
    apply h.degree_le_natDegree_of_order_le hn
    intro z hz
    have h₀ := h.mem_ball_of_mem_zeros hz
    have h₁ := ball_subset_closedBall h₀
    have hh : (fun w ↦ R.eval w) =ᶠ[𝓝 z] q * f :=
      eventually_of_mem (isOpen_ball.mem_nhds h₀) fun w hw ↦ he w (ball_subset_closedBall hw)
    rw [analyticOrderAt_congr hh, analyticOrderAt_mul (hq z h₁) (h.analytic z h₁)]
    exact le_add_self
  refine ⟨hR,?_⟩
  have hh : ∀ z ∈ closedBall c r, q z * f z = 0 := fun z hz ↦ by
    rw [← he z hz, hR, eval_zero]
  obtain ⟨w,hw,hn⟩ := h.exists_ne_zero
  exact (hq.eq_zero_or_eq_zero_of_mul_eq_zero h.analytic hh
    (convex_closedBall c r).isPreconnected).resolve_right fun hh ↦ hn (hh w hw)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F Q : E × ℂ → ℂ} {R : E → ℂ[X]} {a : E} {c : ℂ}

/-- A polynomial of smaller degree in the principal analytic ideal is zero.
The coefficients need not have any regularity. -/
theorem weierstrass_eq_zero_of_eval_eq_mul (hF : AnalyticAt ℂ F (a,c))
    (hn : analyticOrderAt (fun z ↦ F (a,z)) c ≠ ⊤) (hq : AnalyticAt ℂ Q (a,c))
    (hr : ∀ᶠ x in 𝓝 a, (R x).degree < (analyticOrderNatAt (fun z ↦ F (a,z)) c : WithBot ℕ))
    (he : ∀ᶠ p in 𝓝 (a,c), (R p.1).eval p.2 = Q p * F p) :
    R =ᶠ[𝓝 a] 0 ∧ Q =ᶠ[𝓝 (a,c)] 0 := by
  obtain ⟨r,h,ha,hi,hY⟩ := exists_weierstrassDisc hF hn (hq.eventually_analyticAt.and he)
  have hh : ∀ᶠ x in 𝓝 a, R x = 0 ∧ ∀ z ∈ closedBall c r, Q (x,z) = 0 := by
    filter_upwards [hY,hr,h.eventually_degree_eq ha] with x hx hd hh
    obtain ⟨d,hd'⟩ := hh
    rw [← h.degree_eq_order hi, ← hd'] at hd
    exact d.eq_zero_of_eval_eq_mul (q := fun z ↦ Q (x,z)) hd
      (fun z hz ↦ (hx z hz).1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
      (fun z hz ↦ (hx z hz).2)
  refine ⟨hh.mono fun _ h ↦ h.1, ?_⟩
  filter_upwards [prod_mem_nhds hh (closedBall_mem_nhds _ h.pos)] with p hp
  exact hp.1.2 _ hp.2

theorem weierstrass_division_unique {Q' G : E × ℂ → ℂ} {R' : E → ℂ[X]}
    (hF : AnalyticAt ℂ F (a,c)) (hn : analyticOrderAt (fun z ↦ F (a,z)) c ≠ ⊤)
    (hq : AnalyticAt ℂ Q (a,c)) (hq' : AnalyticAt ℂ Q' (a,c))
    (hr : ∀ᶠ x in 𝓝 a, (R x).degree < (analyticOrderNatAt (fun z ↦ F (a,z)) c : WithBot ℕ))
    (hr' : ∀ᶠ x in 𝓝 a, (R' x).degree < (analyticOrderNatAt (fun z ↦ F (a,z)) c : WithBot ℕ))
    (he : ∀ᶠ p in 𝓝 (a,c), G p = Q p * F p + (R p.1).eval p.2)
    (he' : ∀ᶠ p in 𝓝 (a,c), G p = Q' p * F p + (R' p.1).eval p.2) :
    Q =ᶠ[𝓝 (a,c)] Q' ∧ R =ᶠ[𝓝 a] R' := by
  have hd := (hr'.and hr).mono fun x h ↦
    (degree_sub_le (R' x) (R x)).trans_lt (max_lt h.1 h.2)
  have hh := weierstrass_eq_zero_of_eval_eq_mul (R := R' - R) hF hn (hq.sub hq') hd
  have hh' : ∀ᶠ p in 𝓝 (a,c), ((R' - R) p.1).eval p.2 = (Q - Q') p * F p := by
    filter_upwards [he, he'] with p hp hp'
    rw [Pi.sub_apply, Pi.sub_apply, eval_sub, sub_mul]
    linear_combination hp - hp'
  obtain ⟨hu,hv⟩ := hh hh'
  exact ⟨hv.mono fun _ h ↦ sub_eq_zero.mp h, hu.mono fun _ h ↦ (sub_eq_zero.mp h).symm⟩

end ComplexGeometry
