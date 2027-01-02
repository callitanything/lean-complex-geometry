module

public import ComplexGeometry.Sheaf.DirectImage.HigherImageSections
public import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberSecondImage
public import ComplexGeometry.Sheaf.DirectImage.PushforwardSections
public import ComplexGeometry.Sheaf.Support.FiniteSupport

/-!
# Direct images of modules supported on a fiber in all degrees
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite
open Oka.Grauert Oka.Grauert.Resolution

variable {E F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B] [ChartedSpace F B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}

variable [T1Space B] {b : B}
  (hs : ∀ x, p x ≠ b → Subsingleton (moduleStalk A x))

/-- For a module supported on one fiber, compute each cohomology group
as global sections of the corresponding derived direct image. -/
def imageSectionsEquivOfFiber : ∀ q : ℕ, moduleCohomology A q ≃ₗ[ℂ]
    moduleCohomology (higherDirectImage hp A q) 0
  | 0 => (modulePushforwardZero hp A).trans (moduleCohomologyEquiv 0
      (higherDirectImageZeroIso hp A).symm)
  | q+1 => higherImageSectionsEquiv hp q A
      (discreteStalkSupport_pushforward_of_fiber hp hs).subsingleton_moduleCohomology
      (fun j ↦ (hasDiscreteStalkSupport_of_finite (finite_singleton b)
        (subsingleton_higherDirectImage_stalk_off_fiber hp hs (j+1))).subsingleton_moduleCohomology)

/-- The only possible nonzero stalk records the entire cohomology group. -/
def imageGermEquivOfFiber (q : ℕ) :
    moduleCohomology A q ≃ₗ[ℂ] moduleStalk (higherDirectImage hp A q) b :=
  (imageSectionsEquivOfFiber hp hs q).trans
    (LinearEquiv.ofBijective _ (bijective_cohomologyZeroGerm_of_point
      (subsingleton_higherDirectImage_stalk_off_fiber hp hs q)))

include hs in
theorem isZero_image_of_fiber {q : ℕ} (hz : Subsingleton (moduleCohomology A q)) :
    IsZero (higherDirectImage hp A q) := by
  apply isZero_of_subsingleton_moduleStalk
  intro y
  by_cases he : y = b
  · subst y
    exact (imageGermEquivOfFiber hp hs q).surjective.subsingleton
  · exact subsingleton_higherDirectImage_stalk_off_fiber hp hs q y he

end ComplexGeometry
