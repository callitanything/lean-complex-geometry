module

public import ComplexGeometry.Surface.Exceptional.Normal.AffineNormalFrame
import ComplexGeometry.Surface.Exceptional.Coordinates.SphereCovectors

/-!
# Analyticity of the affine tangent and normal frames
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace ExceptionalNeighborhood

theorem analytic_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {z : ℂ} {L : ℂ → V →L[ℂ] W} {v : ℂ → V}
    (hL : AnalyticAt ℂ L z) (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun w ↦ L w (v w)) z :=
  ((ContinuousLinearMap.id ℂ (V →L[ℂ] W)).analyticAt_bilinear _).comp (hL.prod hv)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {i : RiemannSphere → X} {a x : RiemannSphere} {z : ℂ}
variable [FiniteDimensional ℂ E] {P : NormalProjection E i (hyperplane.power (-1))}

open ProjectiveGrowth

namespace Frame.Good

variable {F : Frame P a} (h : F.Good ↑z)

include h

theorem analytic_tangent : AnalyticAt ℂ (affineTangent E i a) z := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  exact ((analytic_alongScale a z).inv (nonzero_alongScale h.sphere)).smul
    (affine_analytic h.reg_tangent)

theorem analytic_lift : AnalyticAt ℂ F.affineLift z := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  exact (analytic_transverseScale a z).smul (affine_analytic h.reg_lift)

theorem analytic_along {f : ℂ → E} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w ↦ F.affineAlong w (f w)) z := by
  have hc : AnalyticAt ℂ F.affineAlong z :=
    (analytic_alongScale a z).smul (affine_analytic h.reg_along)
  exact analytic_apply hc hf

theorem analytic_project {f : ℂ → E} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w ↦ affineProject P a w (f w)) z := by
  have hc : AnalyticAt ℂ (affineProject P a) z :=
    ((analytic_transverseScale a z).inv (nonzero_transverseScale h.sphere)).smul
      (affine_analytic h.reg_normal)
  exact analytic_apply hc hf

end Frame.Good

end ExceptionalNeighborhood

end ComplexGeometry
