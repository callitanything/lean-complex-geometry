module

public import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberImageGerm
public import ComplexGeometry.Divisor.Structure.DivisorIdealSequence
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Surface.Fibration.Divisor.FiberConstants

/-!
# The structure module of the full fiber under direct image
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

omit [T2Space B] in
theorem subsingleton_fiberModule_off (x : X) (hx : p x ≠ b) :
    Subsingleton (moduleStalk (divisorStructureModule (fiberDivisorSection hp b)) x) :=
  (isDivisorLine_divisorModule (LineCocycle.trivial E X) (fiberDivisorSection hp b)).subsingleton
    ((fiberDivisorSection_zero_iff hp b x).not.mpr hx)

/-- Cohomology includes the full nilpotent structure of the fiber. -/
def fiberFirstGermEquiv :
    moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1 ≃ₗ[ℂ]
      moduleStalk (higherDirectImage hp (divisorStructureModule (fiberDivisorSection hp b)) 1) b :=
  firstImageGermEquivOfFiber hp (subsingleton_fiberModule_off hp b)

variable [T2Space X] [PreconnectedSpace X] (hpr : IsProperMap p)
  (hc : ∀ z, IsConnected (p ⁻¹' {z})) (d : Module.finrank ℂ E = 2)

include hpr hc d in
theorem surjective_fiberQuotient_zero :
    Surjective (moduleCohomologyMap 0 (divisorQuotientMap (fiberDivisorSection hp b))) := by
  intro v
  obtain ⟨c,hc',_⟩ := existsUnique_constant_fiber hp b hpr hc d v
  let t := (moduleCohomologyZero (LineCocycle.trivial E X).moduleSheaf).symm
    (((LineCocycle.trivial E X).localCoeffEquiv (U := ⊤) (i := ()) le_top).symm 1)
  refine ⟨c • moduleCohomologyMap 0 (trivialModuleIso E X).hom t,?_⟩
  rw [map_smul,← moduleCohomologyMap_comp,divisorQuotientMap,CategoryTheory.Iso.hom_inv_id_assoc]
  exact hc'

include hpr hc d in
theorem epi_pushforward_fiberQuotient :
    Epi ((holomorphicPushforward hp).map (divisorQuotientMap (fiberDivisorSection hp b))) :=
  epi_pushforward_of_fiber hp (subsingleton_fiberModule_off hp b)
    (surjective_fiberQuotient_zero hp b hpr hc d)

end ComplexGeometry
