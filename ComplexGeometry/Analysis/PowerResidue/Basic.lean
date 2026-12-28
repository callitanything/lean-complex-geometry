module

public import ComplexGeometry.Analysis.Disc.Trace.ArgumentPrinciple
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Residue sums for the finite map given by a power
-/

@[expose] public noncomputable section

open Filter Set Metric Polynomial
open scoped Topology

namespace ComplexGeometry

open Complex Real

/-- For positive degree the value off the origin is the sum of the
simple residues of `F(z) dz / (z^m - t)`. At the origin it is the
Taylor coefficient of degree `m - 1`. -/
def powerResidue (m : ℕ) (F : ℂ → ℂ) (t : ℂ) : ℂ :=
  if t = 0 then iteratedDeriv (m - 1) F 0 / ((m - 1).factorial : ℂ)
  else ∑ z ∈ nthRootsFinset m t, F z / ((m : ℂ) * z ^ (m - 1))

variable {m : ℕ} {t : ℂ} {r : ℝ} {F : ℂ → ℂ}

theorem powerResidue_zero (m : ℕ) (F : ℂ → ℂ) :
    powerResidue m F 0 = iteratedDeriv (m - 1) F 0 / ((m - 1).factorial : ℂ) :=
  ite_eq_left rfl

theorem powerResidue_of_ne (m : ℕ) (F : ℂ → ℂ) (ht : t ≠ 0) :
    powerResidue m F t =
      ∑ z ∈ nthRootsFinset m t, F z / ((m : ℂ) * z ^ (m - 1)) := ite_eq_right ht

theorem mem_ball_of_pow_eq (hm : 0 < m) (hr : 0 < r) (ht : ‖t‖ < r ^ m)
    {z : ℂ} (hz : z ^ m = t) : z ∈ ball (0 : ℂ) r := by
  rw [mem_ball, dist_zero_right, ← pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hm.ne',
    ← norm_pow, hz]
  exact ht

theorem isWeierstrassDisc_pow_sub (hm : 0 < m) (hr : 0 < r) (ht : ‖t‖ < r ^ m) :
    IsWeierstrassDisc (fun z : ℂ ↦ z ^ m - t) 0 r := by
  refine ⟨hr, fun z _ ↦ (analyticAt_id.pow m).sub analyticAt_const, fun z hz ↦ ?_⟩
  exact sub_ne_zero.mpr fun he ↦
    sphere_disjoint_ball.ne_of_mem hz (mem_ball_of_pow_eq hm hr ht he) rfl

theorem discTrace_pow_sub (hm : 0 < m) (hr : 0 < r) (ht : ‖t‖ < r ^ m)
    (hF : AnalyticOnNhd ℂ F (closedBall 0 r)) :
    discTrace (fun z : ℂ ↦ z ^ m - t) (fun z ↦ z * F z / (m : ℂ)) 0 r =
      t * powerResidue m F t := by
  have h := isWeierstrassDisc_pow_sub hm hr ht
  have he : h.zeros = nthRootsFinset m t := by
    ext z
    rw [h.mem_zeros, mem_nthRootsFinset hm, sub_eq_zero]
    exact ⟨And.right, fun hz ↦ ⟨ball_subset_closedBall (mem_ball_of_pow_eq hm hr ht hz), hz⟩⟩
  rw [h.trace_eq_sum (g := fun z ↦ z * F z / (m : ℂ)) (fun z hz ↦ (analyticAt_id.mul (hF z hz)).div_const), he]
  by_cases ht0 : t = 0
  · rw [ht0, zero_mul]
    apply Finset.sum_eq_zero
    intro z hz
    have hz0 : z = 0 := eq_zero_of_pow_eq_zero ((mem_nthRootsFinset hm _).mp hz)
    simp [hz0]
  rw [powerResidue_of_ne _ _ ht0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hez := (mem_nthRootsFinset hm _).mp hz
  have hz0 : z ≠ 0 := fun h0 ↦ ht0 (by rw [← hez, h0, zero_pow hm.ne'])
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hord : analyticOrderNatAt (fun w : ℂ ↦ w ^ m - t) z = 1 := by
    have ha : AnalyticAt ℂ (fun w : ℂ ↦ w ^ m - t) z := (analyticAt_id.pow m).sub analyticAt_const
    rw [analyticOrderNatAt, ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (sub_eq_zero.mpr hez) (by
        rw [((hasDerivAt_pow m z).sub_const t).deriv]
        exact mul_ne_zero hm0 (pow_ne_zero _ hz0))]
    rfl
  rw [hord, Nat.cast_one, one_mul]
  have hpow : z ^ (m - 1) * z = t := by rw [← pow_succ, Nat.sub_add_cancel hm, hez]
  field_simp
  linear_combination F z * hpow

end ComplexGeometry
