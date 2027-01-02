module

public import ComplexGeometry.Manifold.VectorField.ChartVelocity
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import ComplexGeometry.Manifold.Chart.ChartDifferential

/-!
# Complex trajectories and straight time segments in a chart
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {V : X → E} {γ : ℂ → X} {a : X}

/-- An entire trajectory of a holomorphic vector field, in the
preferred coordinates at each point of its image. Only the values
of the field on this image enter the definition. -/
structure IsHolomorphicTrajectory (V : X → E) (γ : ℂ → X) : Prop where
  holomorphic : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ γ
  velocity : ∀ z : ℂ, modelDifferential ℂ E γ z 1 = V (γ z)

namespace IsHolomorphicTrajectory

variable (h : IsHolomorphicTrajectory V γ)

include h

theorem hasDerivAt_chart {z : ℂ} (hz : γ z ∈ (chartAt E a).source) :
    HasDerivAt (chartAt E a ∘ γ) (chartVelocity V a (γ z)) z := by
  have hc := ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ,E)) (n := ∞)
    (chart_mem_maximalAtlas a) hz).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have hd : HasFDerivAt (chartAt E a ∘ γ)
      (fderiv ℂ (chartAt E a ∘ γ) z) z :=
    ((hc.mdifferentiableAt.comp z (h.holomorphic.contMDiffAt.mdifferentiableAt
      (by simp))).differentiableAt).hasFDerivAt
  have he := mfderiv_comp z hc.mdifferentiableAt
    (h.holomorphic.contMDiffAt.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℂ,E)) hz] at he
  have h₁ : fderiv ℂ (chartAt E a ∘ γ) z 1 =
      tangentCoordChange 𝓘(ℂ,E) (γ z) a (γ z) (modelDifferential ℂ E γ z 1) :=
    DFunLike.congr_fun he (1 : ℂ)
  rw [chartVelocity,← h.velocity,← h₁]
  exact hd.hasDerivAt

theorem hasDerivAt_segment {z : ℂ} {t : ℝ}
    (ht : γ (t * z) ∈ (chartAt E a).source) :
    HasDerivAt (fun r : ℝ ↦ chartAt E a (γ (r * z)))
      (z • chartVelocity V a (γ (t * z))) t := by
  have he : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * z) z t := by
    simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const z)
  exact (h.hasDerivAt_chart ht).scomp t he

end IsHolomorphicTrajectory

end ComplexGeometry
