module

import ComplexGeometry.Topology.Period.Path.PeriodSquareTube
public import ComplexGeometry.Algebra.Lattice.Complex.LatticePeriodPair
import ComplexGeometry.Algebra.Lattice.Complex.CenteredPeriodSquare

/-!
# A uniform comparison for a moving real basis of the complex plane
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] {b : B}
  {L : B → Submodule ℤ ℂ} {u v : B → ℂ}

theorem eventually_norm_periodMap_le (hu : ContinuousAt u b) (hv : ContinuousAt v b)
    (hi : LinearIndependent ℝ ![u b,v b]) :
    ∀ᶠ c in 𝓝 b, ∀ w : ℝ × ℝ,
      ‖periodMap (u b) (v b) w‖ ≤ 2 * ‖periodMap (u c) (v c) w‖ := by
  have ha : ∀ᶠ c in 𝓝 b, ∀ w ∈ sphere (0 : ℝ × ℝ) 1,
      ‖periodMap (u b) (v b) w‖ < 2 * ‖periodMap (u c) (v c) w‖ := by
    apply eventually_forall_on_compact (P := fun z ↦ ‖periodMap (u b) (v b) z.1‖ <
      2 * ‖periodMap (u z.2) (v z.2) z.1‖) (isCompact_sphere _ _)
    intro w hw
    have hw₀ : w ≠ 0 := by rintro rfl; simp at hw
    have hm : 0 < ‖periodMap (u b) (v b) w‖ :=
      norm_pos_iff.mpr fun h ↦ hw₀ (injective_periodMap hi (h.trans (map_zero _).symm))
    have hu' : ContinuousAt (fun z : (ℝ × ℝ) × B ↦ u z.2) (w,b) :=
      hu.comp continuousAt_snd
    have hv' : ContinuousAt (fun z : (ℝ × ℝ) × B ↦ v z.2) (w,b) :=
      hv.comp continuousAt_snd
    have h₁ : ContinuousAt (fun z : (ℝ × ℝ) × B ↦ ‖periodMap (u b) (v b) z.1‖) (w,b) := by
      simp only [periodMap_apply]; fun_prop
    have h₂ : ContinuousAt (fun z : (ℝ × ℝ) × B ↦
        2 * ‖periodMap (u z.2) (v z.2) z.1‖) (w,b) := by
      simp only [periodMap_apply]; fun_prop
    exact h₁.eventually_lt h₂ (by dsimp only; linarith)
  filter_upwards [ha] with c hc
  intro w
  by_cases hw : w = 0
  · simp [hw]
  have he : ‖w‖⁻¹ • w ∈ sphere (0 : ℝ × ℝ) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have ht := hc _ he
  rw [map_smul,map_smul,norm_smul,norm_smul,mul_left_comm (2 : ℝ)] at ht
  exact (lt_of_mul_lt_mul_left ht (norm_nonneg _)).le

theorem pair_linear_comb_eq_zero {a d : ℂ} (hi : LinearIndependent ℝ ![a,d]) {z : ℤ × ℤ} :
    z.1 * a + z.2 * d = 0 ↔ z = 0 := by
  rw [← periodMap_int]
  constructor
  · intro h
    have he := injective_periodMap hi (h.trans (map_zero _).symm)
    simp at he
    exact Prod.ext he.1 he.2
  · rintro rfl
    simp [periodMap_apply]

end ComplexGeometry
