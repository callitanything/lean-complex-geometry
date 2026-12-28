module

public import ComplexGeometry.Analysis.Disc.Trace.ArgumentPrinciple
public import ComplexGeometry.Analysis.Cauchy.ParameterDivision
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Order on vertical lines through points of a plane analytic germ
-/

@[expose] public noncomputable section

open Filter Set Metric Complex Real
open scoped Topology

namespace ComplexGeometry

/-- The order on the line through `p` with first coordinate fixed. -/
def verticalOrder (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℕ∞ :=
  analyticOrderAt (fun t ↦ F (p.1,t)) p.2

/-- The ordinary iterated derivative in the second variable. -/
def verticalDeriv (n : ℕ) (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  iteratedDeriv n (fun t ↦ F (p.1,t)) p.2

variable {F G : ℂ × ℂ → ℂ} {a : ℂ × ℂ} {m j : ℕ}

theorem analyticAt_verticalSlice (h : AnalyticAt ℂ F a) :
    AnalyticAt ℂ (fun z ↦ F (a.1,z)) a.2 :=
  h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

theorem analyticAt_verticalDeriv (h : AnalyticAt ℂ F a) (n : ℕ) :
    AnalyticAt ℂ (verticalDeriv n F) a := by
  induction n with
  | zero =>
    convert h using 1
    funext p
    simp [verticalDeriv]
  | succ n ih =>
    convert analyticAt_deriv_snd ih using 1
    funext p
    simp [verticalDeriv, iteratedDeriv_succ]

theorem le_verticalOrder_iff (h : AnalyticAt ℂ F a) :
    m ≤ verticalOrder F a ↔ ∀ i < m, verticalDeriv i F a = 0 :=
  natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticAt_verticalSlice h)

theorem verticalOrder_eq_iff (h : AnalyticAt ℂ F a) :
    verticalOrder F a = m ↔
      (∀ i < m, verticalDeriv i F a = 0) ∧ verticalDeriv m F a ≠ 0 :=
  analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (analyticAt_verticalSlice h)

theorem verticalOrder_le_of_ne_zero (h : AnalyticAt ℂ F a)
    (hn : verticalDeriv m F a ≠ 0) : verticalOrder F a ≤ m := by
  by_contra! hc
  exact hn ((le_verticalOrder_iff (m := m+1) h).mp
    (by simpa using Order.add_one_le_of_lt hc) m (Nat.lt_succ_self _))

theorem eventually_verticalOrder_le (h : AnalyticAt ℂ F a) (hm : verticalOrder F a = m) :
    ∀ᶠ p in 𝓝 a, verticalOrder F p ≤ m := by
  filter_upwards [h.eventually_analyticAt,
    (analyticAt_verticalDeriv h m).continuousAt.eventually_ne
      ((verticalOrder_eq_iff h).mp hm).2] with p hp hn
  exact verticalOrder_le_of_ne_zero hp hn

theorem verticalDeriv_shift (n : ℕ) (F : ℂ × ℂ → ℂ) (φ : ℂ → ℂ) (p : ℂ × ℂ) :
    verticalDeriv n (fun q ↦ F (q.1,φ q.1 + q.2)) p =
      verticalDeriv n F (p.1,φ p.1 + p.2) :=
  congrFun (iteratedDeriv_comp_const_add n (fun z ↦ F (p.1,z)) (φ p.1)) p.2

theorem verticalDeriv_scale (n : ℕ) (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    verticalDeriv n (fun q ↦ F (q.1,q.1*q.2)) p =
      p.1^n * verticalDeriv n F (p.1,p.1*p.2) := by
  induction n generalizing p with
  | zero => simp [verticalDeriv]
  | succ n ih =>
    have e : (fun z ↦ verticalDeriv n (fun q ↦ F (q.1,q.1*q.2)) (p.1,z)) =
        fun z ↦ p.1^n * verticalDeriv n F (p.1,p.1*z) := funext fun z ↦ ih (p.1,z)
    change (iteratedDeriv (n+1) (fun z ↦ F (p.1,p.1*z)) p.2) = _
    rw [iteratedDeriv_succ]
    change deriv (fun z ↦ verticalDeriv n (fun q ↦ F (q.1,q.1*q.2)) (p.1,z)) p.2 = _
    rw [e,deriv_const_mul_field,deriv_comp_mul_left p.1 (fun t ↦ verticalDeriv n F (p.1,t))]
    simp [smul_eq_mul,verticalDeriv,iteratedDeriv_succ,pow_succ,mul_assoc]

end ComplexGeometry
