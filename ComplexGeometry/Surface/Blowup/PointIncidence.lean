module

public import ComplexGeometry.Surface.Blowup.PointDirections

/-!
# Incidence equations in the two blow-up charts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace PointBlowup

def axis (c : Bool) (p : ℂ × ℂ) : ℂ := if c then p.2 else p.1

def model (c : Bool) (z : ℂ × ℂ) : ℂ × ℂ :=
  if c then (z.1 * z.2, z.1) else (z.1, z.1 * z.2)

theorem contDiff_axis (c : Bool) : ContDiff ℂ ∞ (axis c) := by
  cases c
  · exact contDiff_fst
  · exact contDiff_snd

theorem contDiff_model (c : Bool) : ContDiff ℂ ∞ (model c) := by
  cases c
  · exact contDiff_fst.prodMk (contDiff_fst.mul contDiff_snd)
  · exact (contDiff_fst.mul contDiff_snd).prodMk contDiff_fst

@[simp] theorem axis_model (c : Bool) (z : ℂ × ℂ) : axis c (model c z) = z.1 := by
  cases c <;> rfl

@[simp] theorem model_eq_zero (c : Bool) (z : ℂ × ℂ) : model c z = 0 ↔ z.1 = 0 := by
  cases c <;> simp [model, Prod.ext_iff] <;> exact Or.inl

theorem slope_model (c : Bool) {z : ℂ × ℂ} (hz : z.1 ≠ 0) :
    slope (model c z) = (angle c).symm z.2 := by
  cases c
  · rw [slope_fst (show (model false z).1 ≠ 0 from hz)]
    simp [model, mul_div_cancel_left₀ _ hz]
  · rw [slope_snd (show (model true z).2 ≠ 0 from hz)]
    simp [model, mul_div_cancel_left₀ _ hz]

theorem model_axis {c : Bool} {p : ℂ × ℂ} {q : RiemannSphere}
    (hq : q ∈ (angle c).source) (hp : p ≠ 0 → q = slope p) :
    model c (axis c p, angle c q) = p := by
  by_cases h : p = 0
  · simp [h, model_eq_zero, axis]
  obtain rfl := hp h
  cases c
  · have hn : p.1 ≠ 0 := by
      intro he
      simp [affine, slope, he] at hq
    rw [slope_fst hn, (angle false).right_inv (by simp only [angle_target, mem_univ])]
    simp [model, axis, mul_div_cancel₀ _ hn]
  · have hn : p.2 ≠ 0 := by
      intro he
      have hf : p.1 ≠ 0 := fun he' ↦ h (Prod.ext he' he)
      simp [slope, he, hf] at hq
    rw [slope_snd hn, (angle true).right_inv (by simp)]
    simp [model, axis, mul_div_cancel₀ _ hn]

end PointBlowup

end ComplexGeometry
