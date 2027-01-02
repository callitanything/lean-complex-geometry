module

import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberSecondImage
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstBoundary
import ComplexGeometry.Sheaf.Stalk.StalkIsomorphism
import ComplexGeometry.Surface.Divisor.Cohomology.CompactDivisorCohomology
import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology

/-!
# Surjectivity in degree two for the ideal of a full fiber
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

open LineCocycle

include hpr hc d

/-- The structure module of the full Cartier fiber has zero second direct image. -/
theorem isZero_secondImage_fiberQuotient :
    IsZero (higherDirectImage hp (divisorStructureModule (fiberDivisorSection hp b)) 2) := by
  have D := isCompactDivisor_of_connected_fibers hp b hpr hc
  exact isZero_secondImage_of_fiber hp (subsingleton_fiberModule_off hp b)
    (D.subsingleton_cohomology d (LineCocycle.trivial E X) 2 le_rfl)

theorem surjective_fiberIdealSecondMap (y : B) :
    Surjective (moduleStalkMap y (fiberIdealSecondMap hp b)) := by
  have hz := isZero_secondImage_fiberQuotient hp b hpr hc d
  have he := higherDirectImageMap_exact hp (shortExact_fiberIdealSequence hp b hpr hc) 2 y
  apply (LinearMap.surjective_iff_eq_zero_of_exact he).mpr
  change moduleStalkMap y (higherDirectImageMap hp 2
    (divisorQuotientMap (fiberDivisorSection hp b))) = 0
  rw [hz.eq_of_tgt (higherDirectImageMap hp 2
    (divisorQuotientMap (fiberDivisorSection hp b))) 0]
  exact LinearMap.ext fun v ↦ moduleStalkMap_zero_map y v

theorem epi_fiberIdealSecondMap : Epi (fiberIdealSecondMap hp b) :=
  epi_of_surjective_moduleStalkMap _ (surjective_fiberIdealSecondMap hp b hpr hc d)

end ComplexGeometry
