module

public import ComplexGeometry.Sheaf.Fibre.DirectImage.FibreImageGerm
public import ComplexGeometry.Divisor.Structure.DivisorIdealSequence
public import ComplexGeometry.Surface.Fibration.BaseChange.FibreFirstCohomology

/-!
# The structure module of the full fibre under direct image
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

theorem subsingleton_fibreModule_off (x : X) (hx : p x ≠ b) :
    Subsingleton (moduleStalk (divisorStructureModule (fibreDivisorSection hp b)) x) :=
  (isDivisorLine_divisorModule (LineCocycle.trivial E X) (fibreDivisorSection hp b)).subsingleton
    ((fibreDivisorSection_zero_iff hp b x).not.mpr hx)

/-- Cohomology includes the full nilpotent structure of the fibre. -/
def fibreFirstGermEquiv :
    moduleCohomology (divisorStructureModule (fibreDivisorSection hp b)) 1 ≃ₗ[ℂ]
      moduleStalk (higherDirectImage hp (divisorStructureModule (fibreDivisorSection hp b)) 1) b :=
  firstImageGermEquivOfFibre hp (subsingleton_fibreModule_off hp b)

variable [T2Space X] [PreconnectedSpace X] (hpr : IsProperMap p)
  (hc : ∀ z, IsConnected (p ⁻¹' {z})) (d : Module.finrank ℂ E = 2)

include hpr hc d in
theorem surjective_fibreQuotient_zero :
    Surjective (moduleCohomologyMap 0 (divisorQuotientMap (fibreDivisorSection hp b))) := by
  intro v
  obtain ⟨c,hc',_⟩ := existsUnique_constant_fibre hp b hpr hc d v
  let t := (moduleCohomologyZero (LineCocycle.trivial E X).moduleSheaf).symm
    (((LineCocycle.trivial E X).localCoeffEquiv (U := ⊤) (i := ()) le_top).symm 1)
  refine ⟨c • moduleCohomologyMap 0 (trivialModuleIso E X).hom t,?_⟩
  rw [map_smul,← moduleCohomologyMap_comp,divisorQuotientMap,CategoryTheory.Iso.hom_inv_id_assoc]
  exact hc'

include hpr hc d in
theorem epi_pushforward_fibreQuotient :
    Epi ((holomorphicPushforward hp).map (divisorQuotientMap (fibreDivisorSection hp b))) :=
  epi_pushforward_of_fibre hp (subsingleton_fibreModule_off hp b)
    (surjective_fibreQuotient_zero hp b hpr hc d)

end ComplexGeometry
