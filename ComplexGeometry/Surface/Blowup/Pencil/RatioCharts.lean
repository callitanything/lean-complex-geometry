module

public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
import ComplexGeometry.LineBundle.Section.Identity

/-!
# The two ratio coordinates on a resolved pencil
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup.PencilResolution

open Module LineCocycle

open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)
variable {y : PointBlowup e a}

theorem reciprocal_chart (hx : s.val (blowdown e a y) ≠ 0) :
    ∃ b : RiemannSphere, D.projection y ∈ (chartAt ℂ b).source ∧
      (chartAt ℂ b) ∘ D.projection =ᶠ[𝓝 y]
        (fun x ↦ t.val x / s.val x) ∘ blowdown e a := by
  refine ⟨infinity,?_⟩
  rw [chartAt_infinity]
  have h : ∀ z, s.val (blowdown e a z) ≠ 0 →
      D.projection z = atInfinity.symm (t.val (blowdown e a z) / s.val (blowdown e a z)) := by
    intro z hz
    rw [← D.numerator_mul] at hz
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hz
    rw [projection,pencilMap_reciprocal _ _ _ h₁,atInfinity_symm,← D.denominator_mul,
      ← D.numerator_mul,mul_div_mul_right _ _ h₂]
  constructor
  · rw [h y hx]
    exact atInfinity.map_target (by rw [atInfinity_target]; trivial)
  · filter_upwards [(continuous_blowdown e a).continuousAt.eventually
      ((isOpen_nonzero s).mem_nhds hx)] with z hz
    rw [comp_apply,h z hz,atInfinity.right_inv (by rw [atInfinity_target]; trivial)]
    rfl

theorem affine_chart (hx : t.val (blowdown e a y) ≠ 0) :
    ∃ b : RiemannSphere, D.projection y ∈ (chartAt ℂ b).source ∧
      (chartAt ℂ b) ∘ D.projection =ᶠ[𝓝 y]
        (fun x ↦ s.val x / t.val x) ∘ blowdown e a := by
  refine ⟨(↑(0 : ℂ) : RiemannSphere),?_⟩
  rw [chartAt_coe]
  have h : ∀ z, t.val (blowdown e a z) ≠ 0 →
      D.projection z = affine.symm (s.val (blowdown e a z) / t.val (blowdown e a z)) := by
    intro z hz
    rw [← D.denominator_mul] at hz
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hz
    rw [projection,pencilMap_finite _ _ _ h₁,affine_symm,← D.numerator_mul,
      ← D.denominator_mul,mul_div_mul_right _ _ h₂]
  constructor
  · rw [h y hx]
    exact affine.map_target (mem_univ _)
  · filter_upwards [(continuous_blowdown e a).continuousAt.eventually
      ((isOpen_nonzero t).mem_nhds hx)] with z hz
    rw [comp_apply,h z hz,affine.right_inv (mem_univ _)]
    rfl

end ComplexGeometry.PointBlowup.PencilResolution
