module

import ComplexGeometry.Surface.Fibration.DirectImage.HolomorphicSecondVanishing
import ComplexGeometry.LineBundle.Projection.PullbackFrameImage
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.Sheaf.DirectImage.Curve.CurveSecondImage
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberSecondImage

/-!
# Second cohomology for twists from the base of a surface fibration
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [PreconnectedSpace X] (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
  (d : Module.finrank ℂ E = 2)

open Module

variable {ι : Type*} (L : LineCocycle ℂ B ι)

include hpr hc d in
theorem LineCocycle.isZero_secondDirectImage_pullback :
    IsZero (higherDirectImage hp (L.pullback hp).moduleSheaf 2) :=
  isZero_of_subsingleton_moduleStalk fun y ↦
    L.subsingleton_pullbackImageStalk hp y 2 (subsingleton_holomorphicSecondStalk hp y hpr hc d)

/-- Leray comparison in degree two for every line pulled back from a compact curve. -/
def LineCocycle.secondImageEquiv_pullback [CompactSpace B] (hpr : IsProperMap p)
    (hc : ∀ z, IsConnected (p ⁻¹' {z})) (d : finrank ℂ E = 2) :
    (L.pullback hp).cohomology 2 ≃ₗ[ℂ]
      moduleCohomology (higherDirectImage hp (L.pullback hp).moduleSheaf 1) 1 :=
  (L.pullback hp).isCoherent.secondDirectImageEquiv_curve hp hpr
    (L.isZero_secondDirectImage_pullback hp hpr hc d)

end ComplexGeometry
