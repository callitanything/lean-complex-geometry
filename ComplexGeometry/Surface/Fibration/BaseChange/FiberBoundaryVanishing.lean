module

import ComplexGeometry.Surface.Fibration.DirectImage.HolomorphicSecondVanishing
import ComplexGeometry.Sheaf.DirectImage.FrameImage
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstBoundary
import ComplexGeometry.Divisor.Equation.LocalContraction
import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberSecondImage

/-!
# Vanishing of the obstruction to restriction on a full surface fiber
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

open LineCocycle OpenImage

include hpr hc d

theorem subsingleton_fiberIdealSecondStalk (y : B) :
    Subsingleton (moduleStalk (higherDirectImage hp (fiberIdealModule hp b) 2) y) := by
  let P := CurveDivisor.line (CurveDivisor.point b)
  let D := P.domain (P.indexAt y)
  have hy : y ∈ D := P.mem_domain y
  obtain ⟨s,hs,_⟩ := exists_frame_contractSection (fiberDivisorSection hp b)
    (j := P.indexAt y) le_rfl
  exact subsingleton_imageStalk_of_frame hp hs hy 2
    (subsingleton_holomorphicSecondStalk hp y hpr hc d)

theorem isZero_fiberIdealSecondImage :
    IsZero (higherDirectImage hp (fiberIdealModule hp b) 2) :=
  isZero_of_subsingleton_moduleStalk (subsingleton_fiberIdealSecondStalk hp b hpr hc d)

theorem injective_fiberIdealSecondMap (y : B) :
    Injective (moduleStalkMap y (fiberIdealSecondMap hp b)) :=
  fun u v _ ↦ (subsingleton_fiberIdealSecondStalk hp b hpr hc d y).elim u v

theorem fiberFirstBoundary_eq_zero :
    fiberFirstBoundary hp b hpr hc = 0 :=
  LinearMap.ext fun _ ↦ (subsingleton_fiberIdealSecondStalk hp b hpr hc d b).elim _ _

theorem surjective_firstImageFiberRestriction :
    Surjective (firstImageFiberRestriction hp b) :=
  (surjective_firstImageFiberRestriction_iff hp b hpr hc).mpr
    (injective_fiberIdealSecondMap hp b hpr hc d b)

end ComplexGeometry
