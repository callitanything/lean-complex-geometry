module

public import ComplexGeometry.Analysis.PuncturedSpace.Hopf

/-!
# Uniform contraction from one trapping ball
-/

public section

open Function Metric Set

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- One strict trapping ball for a holomorphic map fixing zero forces
uniform contraction there. -/
theorem shrinksUnitBall_of_mapsTo {A : E → E} (h : Differentiable ℂ A) (h₀ : A 0 = 0)
    (hb : MapsTo A (closedBall 0 1) (ball 0 1)) : ShrinksUnitBall A := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨z, hz, hzmax⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    ⟨0, by simp⟩ ((continuous_norm.comp h.continuous).continuousOn)
  let q : ℝ := ‖A z‖
  have hq0 : 0 ≤ q := norm_nonneg _
  have hq1 : q < 1 := by simpa [q, mem_ball, dist_zero_right] using hb hz
  have hmap : MapsTo A (ball (0 : E) 1) (closedBall 0 q) := by
    intro x hx
    simpa [q, mem_closedBall, dist_zero_right] using hzmax (ball_subset_closedBall hx)
  have hbound (x : E) (hx : x ∈ ball (0 : E) 1) : ‖A x‖ ≤ q * ‖x‖ := by
    have hd := Complex.dist_le_div_mul_dist_of_mapsTo_ball h.differentiableOn
      (by simpa [h₀] using hmap) hx
    simpa [h₀, dist_zero_right] using hd
  have hb' : MapsTo A (ball (0 : E) 1) (ball 0 1) :=
    fun x hx ↦ hb (ball_subset_closedBall hx)
  have hiter (n : ℕ) (x : E) (hx : x ∈ ball (0 : E) 1) : ‖A^[n] x‖ ≤ q ^ n := by
    induction n with
    | zero =>
      have hxlt : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
      simpa only [iterate_zero, id_eq, pow_zero] using hxlt.le
    | succ n ih =>
      rw [iterate_succ_apply', pow_succ']
      exact (hbound _ (hb'.iterate n hx)).trans (mul_le_mul_of_nonneg_left ih hq0)
  intro ε hε
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  obtain ⟨n, hn⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  refine ⟨n + 1, ?_⟩
  intro x hx
  rw [iterate_succ_apply]
  have hnorm := hiter n (A x) (hb hx)
  simpa [mem_ball, dist_zero_right] using hnorm.trans_lt hn

end ComplexGeometry
