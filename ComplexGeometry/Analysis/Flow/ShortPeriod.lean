module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic

/-!
# A lower bound for the period of a nonstationary trajectory
-/

@[expose] public noncomputable section

open Filter Function Set Metric
open scoped NNReal Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Subtract the affine path with velocity equal to the velocity at a
point of maximum speed. The mean value inequality applied to both
paths bounds the period without a lower bound on the speed. -/
theorem one_le_norm_mul_of_return {s : Set E} {W : E → E} {K : ℝ≥0}
    (hW : LipschitzOnWith K W s) {z : ℂ} {γ : ℝ → E}
    (hs : MapsTo γ (Icc 0 1) s)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (z • W (γ t)) t)
    (hγ : γ 1 = γ 0) (hz : z ≠ 0) (hn : W (γ 0) ≠ 0) :
    1 ≤ ‖z‖ * (K : ℝ) := by
  let u := fun t ↦ z • W (γ t)
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hc : ContinuousOn γ (Icc 0 1) := fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  have hu : ContinuousOn u (Icc 0 1) :=
    continuousOn_const.smul (hW.continuousOn.comp hc hs)
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h₀⟩ hu.norm
  have hp : 0 < ‖u a‖ :=
    (norm_pos_iff.mpr (smul_ne_zero hz hn)).trans_le (hm h₀)
  have hdist (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖γ t - γ a‖ ≤ ‖u a‖ := by
    refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := u) (fun b hb ↦ (hd b hb).hasDerivWithinAt) (fun b hb ↦ hm hb)
      (convex_Icc (0 : ℝ) 1) ha ht).trans (mul_le_of_le_one_right hp.le ?_)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [ht.1,ht.2,ha.1,ha.2]
  have hdiff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖u t - u a‖ ≤ ‖z‖ * (K : ℝ) * ‖u a‖ := by
    rw [mul_assoc]
    unfold u
    rw [← smul_sub,norm_smul]
    exact mul_le_mul_of_nonneg_left ((hW.norm_sub_le (hs ht) (hs ha)).trans
      (mul_le_mul_of_nonneg_left (hdist t ht) K.coe_nonneg)) (norm_nonneg z)
  have hlin (t : ℝ) : HasDerivAt (fun r : ℝ ↦ r • u a) (u a) t := by
    simpa using (hasDerivAt_id' t).smul_const (u a)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t ↦ u t - u a)
    (fun t ht ↦ ((hd t ht).sub (hlin t)).hasDerivWithinAt) hdiff
    (convex_Icc (0 : ℝ) 1) h₀ h₁
  apply le_of_mul_le_mul_right _ hp
  simpa [Pi.sub_apply,hγ,sub_sub_cancel_left] using h

end ComplexGeometry
