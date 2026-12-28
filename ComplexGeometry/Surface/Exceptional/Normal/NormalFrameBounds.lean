module

public import ComplexGeometry.Surface.Exceptional.Normal.AffineNormalFrame

/-!
# Weighted estimates for the affine tangent and normal frames
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace ExceptionalNeighbourhood

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {i : RiemannSphere → X} {a x : RiemannSphere} {z : ℂ}
variable [FiniteDimensional ℂ E] {P : NormalProjection E i (hyperplane.power (-1))}

open ProjectiveGrowth

namespace Frame.Good

variable {F : Frame P a} (h : F.Good ↑z)

include h

variable {B : ℝ}

theorem norm_tangent (hb : F.size ↑z ≤ B) :
    ‖affineTangent E i a z‖ * weight z ^ 2 ≤ B ^ 3 := by
  have hx : 1 ≤ B := (F.one_le_size ↑z).trans hb
  have ht := norm_ne_zero_iff.mpr (nonzero_transverseScale h.sphere)
  simp only [Frame.size,max_le_iff] at hb
  rw [affineTangent,norm_smul,norm_inv,norm_alongScale,weight_in_chart h.sphere]
  calc
    _ = ‖tangent E i a ↑z‖ * weight (chartAt ℂ a ↑z) ^ 2 := by field_simp
    _ ≤ B * B ^ 2 := by
      have := weight_pos (chartAt ℂ a ↑z)
      gcongr
      · exact hb.2.1
      · exact hb.1
    _ = _ := by ring

omit h in
theorem norm_lift (hb : F.size ↑z ≤ B) :
    ‖F.affineLift z‖ ≤ B ^ 3 * weight z := by
  have hx : 1 ≤ B := (F.one_le_size ↑z).trans hb
  simp only [Frame.size,max_le_iff] at hb
  rw [Frame.affineLift,norm_smul,mul_comm]
  exact mul_le_mul (hb.2.2.2.1.trans (le_self_pow₀ hx (by decide)))
    (norm_transverseScale _ _) (norm_nonneg _) (by positivity)

omit h in
theorem norm_along (hb : F.size ↑z ≤ B) (v : E) :
    ‖F.affineAlong z v‖ ≤ B ^ 3 * weight z ^ 2 * ‖v‖ := by
  have hx : 1 ≤ B := (F.one_le_size ↑z).trans hb
  simp only [Frame.size,max_le_iff] at hb
  refine ((F.affineAlong z).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [Frame.affineAlong,norm_smul,norm_alongScale,mul_comm]
  exact mul_le_mul (hb.2.2.2.2.trans (le_self_pow₀ hx (by decide)))
    (pow_le_pow_left₀ (norm_nonneg _) (norm_transverseScale _ _) _)
    (by positivity) (by positivity)

theorem norm_project (hb : F.size ↑z ≤ B) (v : E) :
    ‖affineProject P a z v‖ * weight z ≤ B ^ 3 * ‖v‖ := by
  have hx : 1 ≤ B := (F.one_le_size ↑z).trans hb
  have ht := norm_ne_zero_iff.mpr (nonzero_transverseScale h.sphere)
  simp only [Frame.size,max_le_iff] at hb
  rw [affineProject,covector_smul_apply,norm_smul,norm_inv,weight_in_chart h.sphere]
  calc
    _ = ‖normal P a ↑z v‖ * weight (chartAt ℂ a ↑z) := by field_simp
    _ ≤ (B * ‖v‖) * B :=
      mul_le_mul (((normal P a ↑z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hb.2.2.1 (norm_nonneg _))) hb.1
        (weight_pos _).le (by positivity)
    _ = B^2 * ‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (by decide)) (norm_nonneg _)

end Frame.Good

end ExceptionalNeighbourhood

end ComplexGeometry
