module

public import ComplexGeometry.Analysis.Disc.Trace.ArgumentPrinciple

/-!
# A bound for the trace and the case of equality
-/

public section

open Filter Function Set Metric
open scoped Topology

namespace ComplexGeometry

namespace IsWeierstrassDisc

variable {f g : ℂ → ℂ} {c : ℂ} {r : ℝ} (h : IsWeierstrassDisc f c r)

include h

theorem norm_trace_le_degree (hg : AnalyticOnNhd ℂ g (closedBall c r))
    (hn : ∀ z ∈ h.zeros, ‖g z‖ ≤ 1) :
    ‖discTrace f g c r‖ ≤ (h.degree : ℝ) := by
  rw [h.trace_eq_sum hg, IsWeierstrassDisc.degree, Nat.cast_sum]
  calc
    ‖∑ y ∈ h.zeros, (analyticOrderNatAt f y : ℂ) * g y‖ ≤
        ∑ y ∈ h.zeros, ‖(analyticOrderNatAt f y : ℂ) * g y‖ := norm_sum_le _ _
    _ ≤ ∑ y ∈ h.zeros, (analyticOrderNatAt f y : ℝ) := by
      apply Finset.sum_le_sum
      intro y hy
      rw [norm_mul, Complex.norm_natCast]
      calc
        (analyticOrderNatAt f y : ℝ) * ‖g y‖ ≤ (analyticOrderNatAt f y : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (hn y hy) (Nat.cast_nonneg _)
        _ = _ := mul_one _

theorem trace_eq_degree_iff (hg : AnalyticOnNhd ℂ g (closedBall c r))
    (hn : ∀ z ∈ h.zeros, ‖g z‖ ≤ 1) :
    discTrace f g c r = (h.degree : ℂ) ↔ ∀ z ∈ h.zeros, g z = 1 := by
  constructor
  · intro he z hz
    have hle (y : ℂ) (hy : y ∈ h.zeros) :
        (analyticOrderNatAt f y : ℝ) * (g y).re ≤ (analyticOrderNatAt f y : ℝ) := by
      have hh : (g y).re ≤ 1 := (Complex.re_le_norm _).trans (hn y hy)
      nlinarith [Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt f y)]
    have hsum : (∑ y ∈ h.zeros, (analyticOrderNatAt f y : ℝ) * (g y).re) =
        ∑ y ∈ h.zeros, (analyticOrderNatAt f y : ℝ) := by
      have hh := congrArg Complex.re he
      rw [h.trace_eq_sum hg] at hh
      simpa [IsWeierstrassDisc.degree, Complex.re_sum, Complex.mul_re] using hh
    have ht := (Finset.sum_eq_sum_iff_of_le hle).mp hsum z hz
    have hp : (0 : ℝ) < analyticOrderNatAt f z := by exact_mod_cast h.order_pos hz
    have hre : (g z).re = 1 := by nlinarith
    have him : (g z).im = 0 := by
      have hsq := Complex.sq_norm_sub_sq_re (g z)
      have hnorm := hn z hz
      have hn0 := norm_nonneg (g z)
      have himsq := sq_nonneg (g z).im
      nlinarith
    apply Complex.ext <;> simp [hre, him]
  · intro hh
    rw [h.trace_eq_sum hg, IsWeierstrassDisc.degree, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro z hz
    rw [hh z hz, mul_one]

end IsWeierstrassDisc

end ComplexGeometry
