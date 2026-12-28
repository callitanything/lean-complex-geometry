module

public import ComplexGeometry.Manifold.Open.OpenDifferential
public import ComplexGeometry.Fibration.Adjunction.FibreJacobian

/-!
# Fibre adjunction inside an open tube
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

/-- The tangent coordinates of a fibre inclusion are unchanged when the
target is restricted to a tube. -/
theorem modelDifferential_fibreToTube (x : ↥(p ⁻¹' {b.val})) :
    modelDifferential F E (fibreToTube hp b) x =
      modelDifferential F E (Subtype.val : ↥(p ⁻¹' {b.val}) → X) x := by
  have he : modelDifferential F E (Subtype.val : ↥(p ⁻¹' {b.val}) → X) x =
      (modelDifferential E E (Subtype.val : fibreTube hp.continuous U → X)
        (fibreToTube hp b x)).comp (modelDifferential F E (fibreToTube hp b) x) :=
    congrArg ContinuousLinearMap.toLinearMap (mfderiv_comp x
      ((contMDiff_subtypeVal (I := 𝓘(ℂ,E)) (U := fibreTube hp.continuous U)
        (n := ∞) _).mdifferentiableAt (by simp))
      ((contMDiff_fibreToTube hp b hi x).mdifferentiableAt (by simp)))
  rw [modelDifferential_openVal] at he
  exact he.symm

theorem fibreJacobian_fibreToTube (e : E ≃ₗ[ℂ] F × G) (x : ↥(p ⁻¹' {b.val})) :
    fibreJacobian e (fibreToTube hp b) (tubeProjection hp.continuous U) x =
      fibreJacobian e (Subtype.val : ↥(p ⁻¹' {b.val}) → X) p x := by
  rw [fibreJacobian,fibreJacobian,modelDifferential_fibreToTube hp b hi,
    modelDifferential_tubeProjection hp]
  rfl

end ComplexGeometry
