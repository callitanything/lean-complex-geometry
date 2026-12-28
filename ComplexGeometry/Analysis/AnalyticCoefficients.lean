module

public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Polynomial families with analytic coefficients
-/

@[expose] public section

open Filter Polynomial
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Only coefficientwise analyticity. A local degree bound is required
separately when evaluating a family. -/
def AnalyticCoefficientsAt (P : E → ℂ[X]) (a : E) : Prop :=
  ∀ k, AnalyticAt ℂ (fun x ↦ (P x).coeff k) a

/-- A monic polynomial of fixed degree specializing to a power of
the local parameter. This includes the constant polynomial one. -/
structure IsWeierstrassPolynomialAt (P : E → ℂ[X]) (a : E) (c : ℂ) (d : ℕ) : Prop where
  coeff : AnalyticCoefficientsAt P a
  central : P a = (X - C c) ^ d
  monic_degree : ∀ᶠ x in 𝓝 a, (P x).Monic ∧ (P x).natDegree = d

/-- The strict degree bound also handles division by a unit. -/
structure IsWeierstrassRemainderAt (R : E → ℂ[X]) (a : E) (d : ℕ) : Prop where
  coeff : AnalyticCoefficientsAt R a
  degree_lt : ∀ᶠ x in 𝓝 a, (R x).degree < (d : WithBot ℕ)

variable {P : E → ℂ[X]} {a : E} {c : ℂ} {d : ℕ}

theorem AnalyticCoefficientsAt.analyticAt_eval (hp : AnalyticCoefficientsAt P a)
    (hd : ∀ᶠ x in 𝓝 a, (P x).natDegree ≤ d) (z : ℂ) :
    AnalyticAt ℂ (fun p : E × ℂ ↦ (P p.1).eval p.2) (a,z) := by
  have hs : AnalyticAt ℂ (fun p : E × ℂ ↦
      ∑ k ∈ Finset.range (d + 1), (P p.1).coeff k * p.2 ^ k) (a,z) := by
    apply Finset.analyticAt_fun_sum
    exact fun k _ ↦ ((hp k).comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow k)
  apply hs.congr
  filter_upwards [(show Tendsto Prod.fst (𝓝 (a,z)) (𝓝 a) from continuousAt_fst).eventually hd] with p h
  exact (eval_eq_sum_range' (Nat.lt_succ_of_le h) p.2).symm

theorem IsWeierstrassPolynomialAt.analyticAt_eval (hp : IsWeierstrassPolynomialAt P a c d)
    (z : ℂ) : AnalyticAt ℂ (fun p : E × ℂ ↦ (P p.1).eval p.2) (a,z) :=
  hp.coeff.analyticAt_eval (hp.monic_degree.mono fun _ h ↦ h.2.le) z

theorem IsWeierstrassRemainderAt.analyticAt_eval (hr : IsWeierstrassRemainderAt P a d)
    (z : ℂ) : AnalyticAt ℂ (fun p : E × ℂ ↦ (P p.1).eval p.2) (a,z) :=
  hr.coeff.analyticAt_eval (d := d)
    (hr.degree_lt.mono fun _ h ↦ natDegree_le_of_degree_le h.le) z

end ComplexGeometry
