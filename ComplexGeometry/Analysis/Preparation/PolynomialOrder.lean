module

public import ComplexGeometry.Analysis.Disc.Trace.DiscPolynomial
public import Mathlib.Analysis.Analytic.Polynomial

/-!
# Analytic and polynomial multiplicities in one variable
-/

public section

open Filter Metric Set Polynomial
open scoped Topology

namespace ComplexGeometry

theorem analyticAt_polynomial_eval (p : ℂ[X]) (z : ℂ) :
    AnalyticAt ℂ (fun w ↦ p.eval w) z :=
  AnalyticOnNhd.eval_polynomial p z (mem_univ _)

theorem analyticOrderAt_polynomial_eval {p : ℂ[X]} (hp : p ≠ 0) (z : ℂ) :
    analyticOrderAt (fun w ↦ p.eval w) z = (p.rootMultiplicity z : ℕ∞) := by
  apply (analyticAt_polynomial_eval p z).analyticOrderAt_eq_natCast.mpr
  refine ⟨_, analyticAt_polynomial_eval _ z, eval_divByMonic_pow_rootMultiplicity_ne_zero z hp, ?_⟩
  filter_upwards with w
  simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, smul_eq_mul] using
    congrArg (eval w) (pow_mul_divByMonic_rootMultiplicity_eq p z).symm

namespace IsWeierstrassDisc

variable {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (h : IsWeierstrassDisc f c r)

theorem roots_polynomial : h.polynomial.roots = h.rootMultiset := by
  rw [← h.prod_rootMultiset, roots_multiset_prod_X_sub_C]

theorem rootMultiplicity_polynomial {z : ℂ} (hz : z ∈ closedBall c r) :
    h.polynomial.rootMultiplicity z = analyticOrderNatAt f z := by
  classical
  by_cases he : z ∈ h.zeros
  · let g := fun w ↦ (X - C w) ^ analyticOrderNatAt f w
    have heq : g z * ∏ w ∈ h.zeros.erase z, g w = h.polynomial :=
      Finset.mul_prod_erase _ g he
    have hn : (∏ w ∈ h.zeros.erase z, g w).eval z ≠ 0 := by
      rw [eval_prod, Finset.prod_ne_zero_iff]
      intro w hw
      simp only [g, eval_pow, eval_sub, eval_X, eval_C]
      exact pow_ne_zero _ (sub_ne_zero.mpr (Finset.mem_erase.mp hw).1.symm)
    have h0 : g z * ∏ w ∈ h.zeros.erase z, g w ≠ 0 := heq ▸ h.monic_polynomial.ne_zero
    rw [← heq, rootMultiplicity_mul h0, rootMultiplicity_eq_zero hn, add_zero]
    exact rootMultiplicity_X_sub_C_pow _ _
  · have hn : f z ≠ 0 := fun hn ↦ he (h.mem_zeros.mpr ⟨hz,hn⟩)
    rw [rootMultiplicity_eq_zero (mt h.eval_polynomial_eq_zero.mp he), analyticOrderNatAt,
      (h.analytic z hz).analyticOrderAt_eq_zero.mpr hn]
    rfl

theorem order_polynomial {z : ℂ} (hz : z ∈ closedBall c r) :
    analyticOrderAt (fun w ↦ h.polynomial.eval w) z = analyticOrderAt f z := by
  rw [analyticOrderAt_polynomial_eval h.monic_polynomial.ne_zero, h.rootMultiplicity_polynomial hz,
    Nat.cast_analyticOrderNatAt (h.order_ne_top hz)]

/-- A nonzero polynomial which is locally a holomorphic multiple of the
disc function at every zero has degree at least the total multiplicity. -/
theorem degree_le_natDegree_of_order_le {p : ℂ[X]} (hp : p ≠ 0)
    (ho : ∀ z ∈ h.zeros, analyticOrderAt f z ≤ analyticOrderAt (fun w ↦ p.eval w) z) :
    h.degree ≤ p.natDegree := by
  classical
  have hl (z) (hz : z ∈ h.zeros) : analyticOrderNatAt f z ≤ p.roots.count z := by
    have he := ho z hz
    rw [← Nat.cast_analyticOrderNatAt (h.order_ne_top (h.mem_zeros.mp hz).1),
      analyticOrderAt_polynomial_eval hp, Nat.cast_le] at he
    rwa [count_roots]
  have hs : h.zeros ⊆ p.roots.toFinset :=
    fun z hz ↦ Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (lt_of_lt_of_le (h.order_pos hz)
      (hl z hz)))
  refine (Finset.sum_le_sum hl).trans ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ Nat.zero_le _)).trans
    (p.roots.toFinset_sum_count_eq.le.trans p.card_roots')

end IsWeierstrassDisc

end ComplexGeometry
