module

public import ComplexGeometry.Surface.Fibration.BaseChange.FiberIdealFirstMap

/-!
# The obstruction to restriction onto the first cohomology of a fiber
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
Cartier fiber to the stalk of the first direct image. -/
def fiberFirstBoundary (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z})) :
    moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1 →ₗ[ℂ]
      moduleStalk (higherDirectImage hp (fiberIdealModule hp b) 2) b :=
  (moduleStalkMap b (higherDirectImageδ hp
    (shortExact_fiberIdealSequence hp b hpr hc) 1)).comp
      (fiberFirstGermEquiv hp b).toLinearMap

abbrev fiberIdealSecondMap :
    higherDirectImage hp (fiberIdealModule hp b) 2 ⟶
      higherDirectImage hp (SheafOfModules.unit (holomorphicStructureSheaf E X)) 2 :=
  higherDirectImageMap hp 2 (divisorIdealMap (fiberDivisorSection hp b))

theorem exact_firstImageFiberRestriction_boundary :
    Function.Exact (firstImageFiberRestriction hp b) (fiberFirstBoundary hp b hpr hc) := by
  let e := fiberFirstGermEquiv hp b
  intro z
  have he := higherDirectImageMap_exact_δ hp (shortExact_fiberIdealSequence hp b hpr hc) 1 b (e z)
  refine he.trans ⟨?_,?_⟩
  · rintro ⟨v,hv⟩
    exact ⟨v,(e.symm.injective.eq_iff.mpr hv).trans (e.symm_apply_apply z)⟩
  · rintro ⟨v,rfl⟩
    exact ⟨v,(e.apply_symm_apply _).symm⟩

theorem exact_fiberFirstBoundary :
    Function.Exact (fiberFirstBoundary hp b hpr hc)
      (moduleStalkMap b (fiberIdealSecondMap hp b)) := by
  intro z
  have he := higherDirectImageδ_exact hp (shortExact_fiberIdealSequence hp b hpr hc) 1 b z
  refine he.trans ⟨?_,?_⟩
  · rintro ⟨v,hv⟩
    obtain ⟨u,rfl⟩ := (fiberFirstGermEquiv hp b).surjective v
    exact ⟨u,hv⟩
  · rintro ⟨u,hu⟩
    exact ⟨fiberFirstGermEquiv hp b u,hu⟩

include hpr hc in
theorem surjective_firstImageFiberRestriction_iff :
    Surjective (firstImageFiberRestriction hp b) ↔
      Function.Injective (moduleStalkMap b (fiberIdealSecondMap hp b)) :=
  (LinearMap.surjective_iff_eq_zero_of_exact
    (exact_firstImageFiberRestriction_boundary hp b hpr hc)).trans
      (LinearMap.injective_iff_eq_zero_of_exact (exact_fiberFirstBoundary hp b hpr hc)).symm

/-- The cokernel on stalks is the kernel of the obstruction map. -/
def fiberIdealCokernelEquiv :
    (moduleStalk (holomorphicFirstDirectImage hp) b ⧸
        LinearMap.range (moduleStalkMap b (fiberIdealFirstMap hp b))) ≃ₗ[ℂ]
      LinearMap.ker (fiberFirstBoundary hp b hpr hc) :=
  (Submodule.quotEquivOfEq _ _ (exact_firstImageFiberRestriction hp b hpr hc).linearMap_ker_eq.symm).trans
    ((firstImageFiberRestriction hp b).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _
        (exact_firstImageFiberRestriction_boundary hp b hpr hc).linearMap_ker_eq.symm))

end ComplexGeometry
