module

import ComplexGeometry.Manifold.Open.OpenDifferential
public import ComplexGeometry.Fibration.Adjunction.FiberJacobian
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection

/-!
# Fiber adjunction inside an open tube
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {X E F B G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace G B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,G) ∞ p) {U : Opens B}
  (b : U) [ChartedSpace F ↥(p ⁻¹' {b.val})]
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ (Subtype.val : ↥(p ⁻¹' {b.val}) → X))

include hi

/-- The tangent coordinates of a fiber inclusion are unchanged when the
target is restricted to a tube. -/
theorem modelDifferential_fiberToTube (x : ↥(p ⁻¹' {b.val})) :
    modelDifferential F E (fiberToTube hp b) x =
      modelDifferential F E (Subtype.val : ↥(p ⁻¹' {b.val}) → X) x := by
  have he : modelDifferential F E (Subtype.val : ↥(p ⁻¹' {b.val}) → X) x =
      (modelDifferential E E (Subtype.val : fiberTube hp.continuous U → X)
        (fiberToTube hp b x)).comp (modelDifferential F E (fiberToTube hp b) x) :=
    congrArg ContinuousLinearMap.toLinearMap (mfderiv_comp x
      ((contMDiff_subtypeVal (I := 𝓘(ℂ,E)) (U := fiberTube hp.continuous U)
        (n := ∞) _).mdifferentiableAt (by simp))
      ((contMDiff_fiberToTube hp b hi x).mdifferentiableAt (by simp)))
  rw [modelDifferential_openVal] at he
  exact he.symm

theorem fiberJacobian_fiberToTube (e : E ≃ₗ[ℂ] F × G) (x : ↥(p ⁻¹' {b.val})) :
    fiberJacobian e (fiberToTube hp b) (tubeProjection hp.continuous U) x =
      fiberJacobian e (Subtype.val : ↥(p ⁻¹' {b.val}) → X) p x := by
  rw [fiberJacobian,fiberJacobian,modelDifferential_fiberToTube hp b hi,
    modelDifferential_tubeProjection hp]
  rfl

end ComplexGeometry
