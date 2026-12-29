module

public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.Derivative.LinearDeterminant

/-!
# Jacobians in fixed tangent charts with different source and target models
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  (e : F ≃ₗ[ℂ] E) {p : X → Y}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
private theorem det_comp_two_frames (A : E →ₗ[ℂ] E) (B : F →ₗ[ℂ] F) (u : E →ₗ[ℂ] F) :
    LinearMap.det (e.toLinearMap.comp (B.comp (u.comp A))) =
      B.det * (LinearMap.det (e.toLinearMap.comp u) * A.det) := by
  have he : e.toLinearMap.comp (B.comp (u.comp A)) =
      (e.toLinearMap.comp (B.comp e.symm.toLinearMap)).comp
        ((e.toLinearMap.comp u).comp A) := by
    ext v
    simp
  rw [he, LinearMap.det_comp, LinearMap.det_comp _ A, LinearMap.det_conj]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem det_chartDifferential_of_equiv (a : X) {x : X}
    (h : p x ∈ (chartAt F (p a)).source) :
    LinearMap.det (e.toLinearMap.comp (chartDifferential E F p a x)) =
      transition E x a x * LinearMap.det (e.toLinearMap.comp (modelDifferential E F p x)) /
        transition F (p x) (p a) (p x) := by
  rw [chartDifferential,det_comp_two_frames]
  change transition F (p a) (p x) (p x) * (_ * transition E x a x) = _
  have hx := mem_chart_source F (p x)
  have he : transition F (p a) (p x) (p x) * transition F (p x) (p a) (p x) = 1 :=
    (transition_comp hx h hx).symm.trans (transition_self hx)
  apply (eq_div_iff (transition_ne_zero hx h)).mpr
  rw [mul_right_comm,he,one_mul,mul_comm]

theorem contMDiffAt_det_chartDifferential {a : X} (hp : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p a) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞
      (fun x ↦ LinearMap.det (e.toLinearMap.comp (chartDifferential E F p a x))) a := by
  apply contMDiffAt_det_of_apply
  intro v
  exact e.toLinearMap.toContinuousLinearMap.contMDiff.contMDiffAt.comp a
    (contMDiffAt_chartDifferential hp v)

end ComplexGeometry
