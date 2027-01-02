module

import ComplexGeometry.Sheaf.Module.Local.StalkNakayama
public import ComplexGeometry.Sheaf.DirectImage.Curve.CurveSecondImage
import ComplexGeometry.Surface.Fibration.BaseChange.FiberImageScalar
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberImageParameter
import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberSecondImage

/-!
# Vanishing of the second direct image of the structure sheaf
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  [PreconnectedSpace X] (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
  (d : Module.finrank ℂ E = 2)

include hpr hc d

theorem subsingleton_holomorphicSecondStalk :
    Subsingleton (moduleStalk (holomorphicHigherDirectImage hp 2) b) := by
  have hf := ((isCoherent_structureSheaf E X).higherDirectImage hp hpr 2).isFiniteType
  let D := (CurveDivisor.line (CurveDivisor.point b)).domain b
  have hb : b ∈ D := CurveDivisor.mem_domain (CurveDivisor.point b) b
  exact subsingleton_moduleStalk_of_surjective_smul hf hb (fiberParameter b le_rfl)
    (fiberParameter_zero b le_rfl hb) (surjective_smul_fiberParameter_second hp b le_rfl hpr hc d hb)

theorem isZero_holomorphicSecondDirectImage :
    IsZero (holomorphicHigherDirectImage hp 2) :=
  isZero_of_subsingleton_moduleStalk fun b ↦ subsingleton_holomorphicSecondStalk hp b hpr hc d

/-- Leray comparison for the structure sheaf over a compact curve. -/
def holomorphicSecondDirectImageEquiv [CompactSpace B] (hpr : IsProperMap p)
    (hc : ∀ z, IsConnected (p ⁻¹' {z})) (d : Module.finrank ℂ E = 2) :
    holomorphicCohomology E X 2 ≃ₗ[ℂ] moduleCohomology (holomorphicFirstDirectImage hp) 1 :=
  (isCoherent_structureSheaf E X).secondDirectImageEquiv_curve hp hpr
    (isZero_holomorphicSecondDirectImage hp hpr hc d)

end ComplexGeometry
