module

public import ComplexGeometry.Surface.Fibration.BaseChange.FiberQuotientImage
import ComplexGeometry.Sheaf.DirectImage.Projection.FirstImageInjection
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.DirectImage.HigherImageSequence
import ComplexGeometry.Sheaf.Stalk.StalkExact
import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology

/-!
# The first direct image of the ideal of a complete fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)

/-- The dual of the pullback of the point line. Its evaluation map
embeds it as the fiber ideal for a nonconstant map on a connected space. -/
abbrev fiberIdealModule :=
  (((CurveDivisor.line (CurveDivisor.point b)).pullback hp).homLine
    (LineCocycle.trivial E X)).moduleSheaf

/-- The map from the first higher direct image of the fiber ideal. -/
abbrev fiberIdealFirstMap :
    higherDirectImage hp (fiberIdealModule hp b) 1 ⟶ holomorphicFirstDirectImage hp :=
  higherDirectImageMap hp 1 (divisorIdealMap (fiberDivisorSection hp b))

/-- Restriction from the stalk of the first higher direct image to
the first cohomology of the full Cartier fiber. -/
def firstImageFiberRestriction :
    moduleStalk (holomorphicFirstDirectImage hp) b →ₗ[ℂ]
      moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1 :=
  (fiberFirstGermEquiv hp b).symm.toLinearMap.comp
    (moduleStalkMap b (higherDirectImageMap hp 1 (divisorQuotientMap (fiberDivisorSection hp b))))

variable [T2Space X] [PreconnectedSpace X] (hpr : IsProperMap p)
  (hc : ∀ z, IsConnected (p ⁻¹' {z})) (d : Module.finrank ℂ E = 2)

include hpr hc

omit [T2Space X] in
theorem shortExact_fiberIdealSequence :
    (divisorIdealSequence (fiberDivisorSection hp b)).ShortExact :=
  shortExact_divisorIdealSequence _ (isCompactDivisor_of_connected_fibers hp b hpr hc).dense

omit [T2Space X] in
theorem exact_firstImageFiberRestriction :
    Function.Exact (moduleStalkMap b (fiberIdealFirstMap hp b))
      (firstImageFiberRestriction hp b) := by
  apply LinearEquiv.postcomp_exact_iff_exact.mpr
  exact higherDirectImageMap_exact hp (shortExact_fiberIdealSequence hp b hpr hc) 1 b

include d in
theorem injective_fiberIdealFirstMap (y : B) :
    Function.Injective (moduleStalkMap y (fiberIdealFirstMap hp b)) :=
  injective_firstImageMap_of_epi hp (shortExact_fiberIdealSequence hp b hpr hc)
    (epi_pushforward_fiberQuotient hp b hpr hc d) y

include d in
theorem mono_fiberIdealFirstMap : Mono (fiberIdealFirstMap hp b) :=
  mono_of_injective_moduleStalkMap _ (injective_fiberIdealFirstMap hp b hpr hc d)

include d in
theorem bijective_fiberIdealFirstMap_off (y : B) (hy : y ≠ b) :
    Bijective (moduleStalkMap y (fiberIdealFirstMap hp b)) := by
  refine ⟨injective_fiberIdealFirstMap hp b hpr hc d y,?_⟩
  have he := higherDirectImageMap_exact hp (shortExact_fiberIdealSequence hp b hpr hc) 1 y
  have hz := subsingleton_higherDirectImage_stalk_off_fiber hp
    (subsingleton_fiberModule_off hp b) 1 y hy
  intro v
  exact (he v).mp (hz.elim _ _)

end ComplexGeometry
