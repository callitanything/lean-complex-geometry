module

public import ComplexGeometry.Surface.Fibration.BaseChange.FibreIdealFirstMap

/-!
# The obstruction to restriction onto the first cohomology of a fibre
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

open Module

variable [PreconnectedSpace X] (hpr : IsProperMap p)
  (hc : ∀ z, IsConnected (p ⁻¹' {z}))

/-- The obstruction to lifting a first cohomology class on the full
Cartier fibre to the stalk of the first direct image. -/
def fibreFirstBoundary (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z})) :
    moduleCohomology (divisorStructureModule (fibreDivisorSection hp b)) 1 →ₗ[ℂ]
      moduleStalk (higherDirectImage hp (fibreIdealModule hp b) 2) b :=
  (moduleStalkMap b (higherDirectImageδ hp
    (shortExact_fibreIdealSequence hp b hpr hc) 1)).comp
      (fibreFirstGermEquiv hp b).toLinearMap

abbrev fibreIdealSecondMap :
    higherDirectImage hp (fibreIdealModule hp b) 2 ⟶
      higherDirectImage hp (SheafOfModules.unit (holomorphicStructureSheaf E X)) 2 :=
  higherDirectImageMap hp 2 (divisorIdealMap (fibreDivisorSection hp b))

theorem exact_firstImageFibreRestriction_boundary :
    Function.Exact (firstImageFibreRestriction hp b) (fibreFirstBoundary hp b hpr hc) := by
  let e := fibreFirstGermEquiv hp b
  intro z
  have he := higherDirectImageMap_exact_δ hp (shortExact_fibreIdealSequence hp b hpr hc) 1 b (e z)
  refine he.trans ⟨?_,?_⟩
  · rintro ⟨v,hv⟩
    exact ⟨v,(e.symm.injective.eq_iff.mpr hv).trans (e.symm_apply_apply z)⟩
  · rintro ⟨v,rfl⟩
    exact ⟨v,(e.apply_symm_apply _).symm⟩

theorem exact_fibreFirstBoundary :
    Function.Exact (fibreFirstBoundary hp b hpr hc)
      (moduleStalkMap b (fibreIdealSecondMap hp b)) := by
  intro z
  have he := higherDirectImageδ_exact hp (shortExact_fibreIdealSequence hp b hpr hc) 1 b z
  refine he.trans ⟨?_,?_⟩
  · rintro ⟨v,hv⟩
    obtain ⟨u,rfl⟩ := (fibreFirstGermEquiv hp b).surjective v
    exact ⟨u,hv⟩
  · rintro ⟨u,hu⟩
    exact ⟨fibreFirstGermEquiv hp b u,hu⟩

include hpr hc in
theorem surjective_firstImageFibreRestriction_iff :
    Surjective (firstImageFibreRestriction hp b) ↔
      Function.Injective (moduleStalkMap b (fibreIdealSecondMap hp b)) :=
  (LinearMap.surjective_iff_eq_zero_of_exact
    (exact_firstImageFibreRestriction_boundary hp b hpr hc)).trans
      (LinearMap.injective_iff_eq_zero_of_exact (exact_fibreFirstBoundary hp b hpr hc)).symm

/-- The cokernel on stalks is the kernel of the obstruction map. -/
def fibreIdealCokernelEquiv :
    (moduleStalk (holomorphicFirstDirectImage hp) b ⧸
        LinearMap.range (moduleStalkMap b (fibreIdealFirstMap hp b))) ≃ₗ[ℂ]
      LinearMap.ker (fibreFirstBoundary hp b hpr hc) :=
  (Submodule.quotEquivOfEq _ _ (exact_firstImageFibreRestriction hp b hpr hc).linearMap_ker_eq.symm).trans
    ((firstImageFibreRestriction hp b).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _
        (exact_firstImageFibreRestriction_boundary hp b hpr hc).linearMap_ker_eq.symm))

end ComplexGeometry
