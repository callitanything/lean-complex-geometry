module

import ComplexGeometry.Analysis.Cousin.Correction
public import Mathlib.Analysis.Complex.CauchyIntegral
public import ComplexGeometry.Analysis.Cousin.GrowthPartition
public import ComplexGeometry.Analysis.Cousin.Patching
import ComplexGeometry.Analysis.Cousin.GrowthTransform

/-!
# Uniform additive Cousin splitting in nonnegative degrees

Work on the affine chart, with growth at infinity measured by max(1,|z|).
The estimate is independent of the nonnegative power of this weight.
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti Metric MeasureTheory
open scoped Topology ComplexConjugate ContDiff

namespace ComplexGeometry.ProjectiveGrowth

namespace Cover

variable {ι : Type*} [Fintype ι] (A : Cover ι)

/-- One constant controls all degrees. The holomorphic local solutions have
the same order of growth at infinity as the given cocycle. -/
theorem exists_splitting_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (M : ℝ) (c : ι → ι → ℂ → ℂ), 0 ≤ M →
      A.IsCocycle c →
      (∀ i j z, z ∈ A.U i → z ∈ A.U j → ‖c i j z‖ ≤ M * weight z ^ n) →
      ∃ b : ι → ℂ → ℂ,
        (∀ i z, z ∈ A.U i → AnalyticAt ℂ (b i) z) ∧
        (∀ i j z, z ∈ A.U i → z ∈ A.U j → b i z - b j z = c i j z) ∧
        (∀ i z, z ∈ A.U i → ‖b i z‖ ≤ C * M * weight z ^ n) := by
  obtain ⟨B,hB,hb⟩ := A.exists_bound
  let N : ℝ := Fintype.card ι
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have ht := cauchyBound_pos A.one_le
  let C := N + 2 * cauchyBound A.radius * (N * B)
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro n M c hM hc hm
  have hw (z : ℂ) : 0 ≤ weight z ^ n := pow_nonneg (weight_pos z).le _
  have he (z : ℂ) : ‖A.error c z‖ ≤ (N * B * M) * weight z ^ n := by
    rw [mul_assoc (N * B)]
    exact hc.norm_error hB (mul_nonneg hM (hw z))
      (fun k ↦ hb k z) (fun i j ↦ hm i j z)
  obtain ⟨u,hu,hue,hub⟩ := exists_solution A.one_le hc.support_error hc.smooth_error
    (by positivity : 0 ≤ N * B * M) he
  refine ⟨fun i z ↦ A.patch c i z - u z, ?_, ?_, ?_⟩
  · intro i z hi
    have hd : DifferentiableOn ℂ (fun w ↦ A.patch c i w - u w) (A.U i) := by
      intro w hw
      apply DifferentiableAt.differentiableWithinAt
      have hf := (hc.smooth_patch hw).differentiableAt (by simp)
      have hg := hu.differentiable one_ne_zero w
      apply (differentiableAt_iff (hf.sub hg)).mpr
      change dbar (fun x ↦ A.patch c i x - u x) w = 0
      rw [dbar_sub hf hg, ← hc.error_eq hw, show dbar u w = _ from hue w, sub_self]
    exact hd.analyticAt ((A.isOpen i).mem_nhds hi)
  · intro i j z hi hj
    rw [sub_sub_sub_cancel_right,hc.patch_sub hi hj]
  · intro i z hi
    have ha := norm_patch (mul_nonneg hM (hw z)) (fun k ↦ hm i k z hi)
    calc
      _ ≤ ‖A.patch c i z‖ + ‖u z‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add ha (hub z)
      _ = C * M * weight z ^ n := by dsimp [C,N]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hM) (hw z)

end Cover

end ComplexGeometry.ProjectiveGrowth
