module

public import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberImageSupport
public import ComplexGeometry.Sheaf.Cohomology.DegreeOne.ModuleFirstEdge
import ComplexGeometry.Sheaf.Stalk.StalkIsomorphism
import ComplexGeometry.Sheaf.DirectImage.PushforwardSections
public import ComplexGeometry.Sheaf.Support.FiniteSupport
import ComplexGeometry.Sheaf.Stalk.StalkExact

/-!
# The first direct image stalk of a module on a single fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
  {p : M → N} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

variable [T1Space N] {b : N}
  (hs : ∀ x, p x ≠ b → Subsingleton (moduleStalk A x))

include hs in
theorem bijective_firstImageGerm_of_fiber :
    Bijective (cohomologyZeroGerm (higherDirectImage hp A 1) b) := by
  have hs' := subsingleton_higherDirectImage_stalk_off_fiber hp hs 1
  have hd := hasDiscreteStalkSupport_of_finite (finite_singleton b) hs'
  refine ⟨?_,hd.surjective_cohomologyZeroGerm b⟩
  intro v w he
  apply (moduleCohomologyZero _).injective
  apply eq_of_moduleGerm_eq
  intro y hy
  by_cases h : y = b
  · subst y
    exact he
  · exact (hs' y h).elim _ _

/-- For a module supported over one point, the degree-one edge map
identifies its cohomology with the stalk at this point. -/
def firstImageGermEquivOfFiber (hs : ∀ x, p x ≠ b → Subsingleton (moduleStalk A x)) :
    moduleCohomology A 1 ≃ₗ[ℂ] moduleStalk (higherDirectImage hp A 1) b :=
  let h := discreteStalkSupport_pushforward_of_fiber hp hs
  (LinearEquiv.ofBijective (moduleFirstEdge hp A)
    ⟨moduleFirstEdge_injective hp A (h.subsingleton_moduleCohomology 0),
      moduleFirstEdge_surjective hp A (h.subsingleton_moduleCohomology 1)⟩).trans
    (LinearEquiv.ofBijective _ (bijective_firstImageGerm_of_fiber hp hs))

theorem epi_pushforward_of_fiber {f : B ⟶ A}
    (hs : ∀ x, p x ≠ b → Subsingleton (moduleStalk A x))
    (hf : Surjective (moduleCohomologyMap 0 f)) :
    Epi ((holomorphicPushforward hp).map f) := by
  apply epi_of_surjective_moduleStalkMap
  intro y v
  have hd := discreteStalkSupport_pushforward_of_fiber hp hs
  obtain ⟨w,rfl⟩ := hd.surjective_cohomologyZeroGerm y v
  obtain ⟨a,rfl⟩ := (modulePushforwardZero hp A).surjective w
  obtain ⟨t,rfl⟩ := hf a
  rw [modulePushforwardZero_naturality,cohomologyZeroGerm_naturality]
  exact ⟨_,rfl⟩

end ComplexGeometry
