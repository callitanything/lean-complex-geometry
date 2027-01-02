module

import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberImageCohomology
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberImageParameter
import ComplexGeometry.Sheaf.Stalk.StalkIsomorphism
import ComplexGeometry.Surface.Divisor.Cohomology.CompactDivisorCohomology
import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology

/-!
# All higher images of a full fiber in degrees at least two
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

/-- The full fiber, with all its multiplicities, has no higher images
in degrees at least two. -/
theorem isZero_higherImage_fiberQuotient (q : ℕ) (hq : 2 ≤ q) :
    IsZero (higherDirectImage hp (divisorStructureModule (fiberDivisorSection hp b)) q) := by
  have D := isCompactDivisor_of_connected_fibers hp b hpr hc
  exact isZero_image_of_fiber hp (subsingleton_fiberModule_off hp b)
    (D.subsingleton_cohomology d (LineCocycle.trivial E X) q hq)

theorem surjective_fiberIdealMap (q : ℕ) (hq : 2 ≤ q) (y : B) :
    Surjective (moduleStalkMap y (fiberIdealMap hp b q)) := by
  have hz := isZero_higherImage_fiberQuotient hp b hpr hc d q hq
  have he := higherDirectImageMap_exact hp (shortExact_fiberIdealSequence hp b hpr hc) q y
  apply (LinearMap.surjective_iff_eq_zero_of_exact he).mpr
  change moduleStalkMap y (higherDirectImageMap hp q
    (divisorQuotientMap (fiberDivisorSection hp b))) = 0
  rw [hz.eq_of_tgt (higherDirectImageMap hp q
    (divisorQuotientMap (fiberDivisorSection hp b))) 0]
  exact LinearMap.ext fun v ↦ moduleStalkMap_zero_map y v

end ComplexGeometry
