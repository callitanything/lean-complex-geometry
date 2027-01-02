module

import ComplexGeometry.Analysis.Jet.Initial
public import Mathlib.Analysis.Complex.AbsMax
public import ComplexGeometry.Analysis.Jet.Homogeneous

/-!
# A Schwarz estimate from the first homogeneous terms
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Radial

open Filter MvPolynomial
open scoped Topology

open Metric

variable {ι : Type*} [Fintype ι] {f : (ι → ℂ) → ℂ} {r B : ℝ} {n : ℕ}

/-- Vanishing through degree `n - 1` saves a factor of `2 ^ n` on the half ball. -/
theorem norm_le_of_jet_eq_zero (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (2 * r)))
    (hb : ∀ v ∈ closedBall 0 (2 * r), ‖f v‖ ≤ B)
    (hz : ∀ k < n, jet f k = 0) {v : ι → ℂ} (hv : v ∈ closedBall 0 r) :
    2 ^ n * ‖f v‖ ≤ B := by
  have h0 := hf 0 (mem_closedBall_self (by positivity))
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 2, z • v ∈ closedBall 0 (2 * r) := by
    intro z hz
    rw [mem_closedBall_zero_iff, norm_smul]
    exact mul_le_mul (mem_closedBall_zero_iff.mp hz)
      (mem_closedBall_zero_iff.mp hv) (norm_nonneg _) (by norm_num)
  let u := fun z : ℂ ↦ f (z • v)
  let g := (swap dslope (0 : ℂ))^[n] u
  have hg : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 2) := by
    have hu : AnalyticOnNhd ℂ u (closedBall 0 2) :=
      fun z hz ↦ (hf _ (hmem z hz)).comp (f := fun t : ℂ ↦ t • v)
        (analyticAt_id.fun_smul analyticAt_const)
    exact hu.iterate_dslope 0 n
  have hpow (t : ℂ) : 2 ^ n * ‖g t‖ ≤ B ↔ ‖g t‖ ≤ B / 2 ^ n := by
    rw [mul_comm, le_div_iff₀ (by positivity)]
  have h1 : g 1 = f v := by simpa using eq_pow_mul_dslope h0 hz v 1
  rw [← h1, hpow]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.differentiableOn.diffContOnCl_ball subset_rfl) ?_
    (subset_closure (by simp : (1 : ℂ) ∈ ball 0 2))
  intro z hz'
  have hz2 := frontier_ball_subset_sphere hz'
  have hbound := hb _ (hmem z (sphere_subset_closedBall hz2))
  rw [← eq_pow_mul_dslope h0 hz, norm_mul, norm_pow,
    show ‖z‖ = 2 by simpa [mem_sphere] using hz2] at hbound
  exact (hpow z).mp hbound

end ComplexGeometry.Radial
