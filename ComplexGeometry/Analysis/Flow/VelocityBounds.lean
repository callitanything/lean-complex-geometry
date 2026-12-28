module

public import ComplexGeometry.Analysis.Flow.ShortPeriod
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Distances along short trajectories and along bounded times near a stationary point
-/

@[expose] public noncomputable section

open Filter Function Set Metric
open scoped NNReal Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {γ : ℝ → E} {z : ℂ} {W : E → E} {t : ℝ}

/-- A velocity bound along a time segment controls displacement. -/
theorem dist_le_of_bounded_velocity (ht : t ∈ Icc (0 : ℝ) 1)
    (hd : ∀ u ∈ Icc (0 : ℝ) t, HasDerivAt γ (z • W (γ u)) u)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ u ∈ Icc (0 : ℝ) t, ‖W (γ u)‖ ≤ M) :
    dist (γ t) (γ 0) ≤ ‖z‖ * M := by
  have he (u : ℝ) (hu : u ∈ Icc 0 t) : ‖z • W (γ u)‖ ≤ ‖z‖ * M := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb u hu) (norm_nonneg z)
  rw [dist_eq_norm]
  refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun u ↦ z • W (γ u)) (fun u hu ↦ (hd u hu).hasDerivWithinAt) he
    (convex_Icc _ _) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)).trans
    (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hM) ?_)
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact ht.2

/-- Within a Lipschitz chart, a zero of the velocity controls the
displacement by the initial distance for every bounded complex time. -/
theorem dist_le_of_stationary_velocity {s : Set E} {K : ℝ≥0} {c : E} {T : ℝ}
    (hW : LipschitzOnWith K W s) (hc : c ∈ s) (h₀ : W c = 0) (hz : ‖z‖ ≤ T)
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : MapsTo γ (Icc 0 t) s)
    (hd : ∀ u ∈ Icc (0 : ℝ) t, HasDerivAt γ (z • W (γ u)) u) :
    dist (γ t) c ≤ dist (γ 0) c * Real.exp (T * K) := by
  have h (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivAt (fun r ↦ γ r - c) (z • W (γ u)) u := (hd u hu).sub_const c
  have hm (u : ℝ) (hu : u ∈ Ico 0 t) :
      ‖z • W (γ u)‖ ≤ T * (K : ℝ) * ‖γ u - c‖ + 0 := by
    have hb := hW.norm_sub_le (hs (Ico_subset_Icc_self hu)) hc
    rw [h₀,sub_zero] at hb
    rw [norm_smul,add_zero,mul_assoc]
    exact mul_le_mul hz hb (norm_nonneg _) ((norm_nonneg z).trans hz)
  have he := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun r ↦ γ r - c) (f' := fun r ↦ z • W (γ r))
    (fun r hr ↦ (h r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (h r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    le_rfl hm t (right_mem_Icc.mpr ht.1)
  rw [sub_zero,gronwallBound_ε0] at he
  rw [dist_eq_norm,dist_eq_norm]
  exact he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (mul_nonneg ((norm_nonneg _).trans hz) K.coe_nonneg) ht.2))
    (norm_nonneg _))

end ComplexGeometry
