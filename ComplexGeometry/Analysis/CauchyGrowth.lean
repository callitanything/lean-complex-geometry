module

public import TauCeti.Analysis.Complex.Pompeiu.Holder.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A global supremum bound for compactly supported Cauchy data

Only the radius of the supporting disc enters the bound.
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti Metric MeasureTheory
open scoped Topology ComplexConjugate ContDiff

namespace ComplexGeometry.ProjectiveGrowth

def cauchyBound (r : ℝ) : ℝ :=
  max (6 * r) (2 * Real.pi⁻¹ * volume.real (closedBall (0 : ℂ) r))

theorem cauchyBound_pos {r : ℝ} (hr : 1 ≤ r) : 0 < cauchyBound r :=
  lt_of_lt_of_le (by linarith : 0 < 6 * r) (le_max_left _ _)

theorem norm_cauchyTransform {f : ℂ → ℂ} {r M : ℝ} (hr : 1 ≤ r)
    (hs : support f ⊆ closedBall 0 r) (hc : Continuous f) (hm : ∀ z, ‖f z‖ ≤ M) (z : ℂ) :
    ‖cauchyTransform f z‖ ≤ cauchyBound r * M := by
  have hM := (norm_nonneg _).trans (hm 0)
  rcases le_total ‖z‖ (2 * r) with hz | hz
  · rw [cauchyTransform_apply]
    have hz' : z ∈ closedBall (0 : ℂ) (2 * r) := by simpa using hz
    refine (norm_pi_inv_smul_integral_sub_inv_smul_le (by linarith : 0 ≤ r)
      (by linarith : 0 ≤ 2 * r) hs hm hz').trans ?_
    rw [show 2 * (r + 2 * r) = 6 * r by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hM
  · have hi : Integrable f volume := hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs)
    have hb : (∫ w, ‖f w‖) ≤ volume.real (closedBall (0 : ℂ) r) * M := by
      let D := closedBall (0 : ℂ) r
      have hs' : ∀ w, w ∉ D → ‖f w‖ = 0 :=
        fun w h ↦ norm_eq_zero.mpr (not_ne_iff.mp (mt (@hs w) h))
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs']
      calc
        _ ≤ ∫ _ in D, M := integral_mono hi.norm.integrableOn
          (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne) hm
        _ = _ := by rw [setIntegral_const, smul_eq_mul]
    calc
      _ ≤ ‖z‖ * ‖cauchyTransform f z‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (by linarith)
      _ ≤ _ := norm_mul_norm_cauchyTransform_le hs hi hz
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * Real.pi⁻¹)
      _ ≤ cauchyBound r * M := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hM

end ComplexGeometry.ProjectiveGrowth
