module

public import ComplexGeometry.Analysis.Preparation.CauchyRemainder
public import ComplexGeometry.Analysis.Preparation.DiscCauchy

/-!
# A boundary formula for division by a polynomial
-/

public section

open Filter Metric Polynomial Set Real Complex

namespace ComplexGeometry

variable {p : ℂ[X]} {d : ℕ} {c z : ℂ} {r : ℝ} {A G : ℂ → ℂ}

private theorem divided_difference_formula (hd : p.natDegree ≤ d)
    {w u v : ℂ} (he : u = p.eval w * v) (hn : w ≠ z) :
    (w - z)⁻¹ • u - p.eval z * ((w - z)⁻¹ • v) =
      ∑ k ∈ Finset.range (d + 1), ∑ j ∈ Finset.range k,
        (p.coeff k * z ^ j) * (w ^ (k - 1 - j) * v) := by
  have hh (k : ℕ) : (∑ j ∈ Finset.range k, (p.coeff k * z ^ j) * (w ^ (k - 1 - j) * v))
      * (w - z) = (p.coeff k * w ^ k - p.coeff k * z ^ k) * v := by
    have ht : (∑ j ∈ Finset.range k, (p.coeff k * z ^ j) * (w ^ (k - 1 - j) * v)) =
        p.coeff k * (∑ j ∈ Finset.range k, z ^ j * w ^ (k - 1 - j)) * v := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [ht, geom_sum₂_comm, mul_right_comm, mul_assoc (p.coeff k), geom_sum₂_mul]
    ring
  apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
  rw [Finset.sum_mul, Finset.sum_congr rfl (fun k _ ↦ hh k), ← Finset.sum_mul,
    Finset.sum_sub_distrib, ← eval_eq_sum_range' (Nat.lt_succ_of_le hd),
    ← eval_eq_sum_range' (Nat.lt_succ_of_le hd), he, smul_eq_mul, smul_eq_mul]
  field_simp

private theorem integral_divided_difference (hr : 0 ≤ r)
    (ha : ContinuousOn A (sphere c r)) (p : ℂ[X]) (d : ℕ) (z : ℂ) :
    (2 * π * I)⁻¹ * (∮ w in C(c,r), ∑ k ∈ Finset.range (d + 1), ∑ j ∈ Finset.range k,
      (p.coeff k * z ^ j) * (w ^ (k - 1 - j) * A w)) =
    (cauchyRemainder p d A c r).eval z := by
  let H := fun k j : ℕ ↦ fun w : ℂ ↦ (p.coeff k * z ^ j) * (w ^ (k - 1 - j) * A w)
  have hc (k j) : ContinuousOn (H k j) (sphere c r) :=
    continuousOn_const.mul ((continuousOn_id.pow _).mul ha)
  have hs (k) : ContinuousOn (fun w ↦ ∑ j ∈ Finset.range k, H k j w) (sphere c r) :=
    continuousOn_finsetSum _ (fun j _ ↦ hc k j)
  rw [circleIntegral.integral_fun_sum (fun k _ ↦ (hs k).circleIntegrable hr), Finset.mul_sum,
    cauchyRemainder, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [circleIntegral.integral_fun_sum (fun j _ ↦ (hc k j).circleIntegrable hr), Finset.mul_sum,
    eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [H]
  rw [circleIntegral.integral_const_mul, eval_mul, eval_C, eval_pow, eval_X, circleMoment]
  ring

/-- If the boundary values of an analytic function are a polynomial
times a continuous weight, its quotient is the Cauchy transform of that
weight and the remainder is given by finitely many contour moments. -/
theorem discCauchy_division (hg : AnalyticOnNhd ℂ G (closedBall c r))
    (ha : ContinuousOn A (sphere c r)) (hd : p.natDegree ≤ d)
    (he : ∀ w ∈ sphere c r, G w = p.eval w * A w) (hz : z ∈ ball c r) :
    G z = discCauchy A c r z * p.eval z + (cauchyRemainder p d A c r).eval z := by
  have hr := (pos_of_mem_ball hz).le
  have hn : ∀ w ∈ sphere c r, w - z ≠ 0 :=
    fun w hw ↦ sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hw hz)
  have hc : ContinuousOn (fun w ↦ (w - z)⁻¹) (sphere c r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hn
  have hf : ContinuousOn (fun w ↦ (w - z)⁻¹ • G w) (sphere c r) :=
    hc.smul (hg.continuousOn.mono sphere_subset_closedBall)
  have hq : ContinuousOn (fun w ↦ p.eval z * ((w - z)⁻¹ • A w)) (sphere c r) :=
    continuousOn_const.mul (hc.smul ha)
  have hh := circleIntegral.integral_congr hr fun w hw ↦
    divided_difference_formula hd (he w hw) (sub_ne_zero.mp (hn w hw))
  rw [circleIntegral.integral_sub (hf.circleIntegrable hr) (hq.circleIntegrable hr),
    circleIntegral.integral_const_mul] at hh
  rw [← discCauchy_eq hg hz, ← integral_divided_difference hr ha, ← hh,
    discCauchy, discCauchy]
  ring

end ComplexGeometry
