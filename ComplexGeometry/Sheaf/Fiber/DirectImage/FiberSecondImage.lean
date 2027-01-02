module

public import ComplexGeometry.Sheaf.DirectImage.Curve.SecondImageEdge
public import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberImageSupport
public import ComplexGeometry.Sheaf.Support.FiniteSupport
import ComplexGeometry.Sheaf.Stalk.StalkExact
import ComplexGeometry.Sheaf.Stalk.StalkIsomorphism

/-!
# Second direct images of modules supported on one fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite
open Oka.Grauert Oka.Grauert.Resolution

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
  {p : M → N} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

theorem isZero_of_subsingleton_moduleStalk (h : ∀ x, Subsingleton (moduleStalk A x)) :
    IsZero A := by
  rw [IsZero.iff_id_eq_zero]
  exact moduleStalkMap_ext fun x _ ↦ (h x).elim _ _

theorem bijective_cohomologyZeroGerm_of_point [T1Space M] {b : M}
    (hs : ∀ x, x ≠ b → Subsingleton (moduleStalk A x)) :
    Bijective (cohomologyZeroGerm A b) := by
  have hd := hasDiscreteStalkSupport_of_finite (finite_singleton b) hs
  refine ⟨?_,hd.surjective_cohomologyZeroGerm b⟩
  intro v w he
  apply (moduleCohomologyZero _).injective
  apply eq_of_moduleGerm_eq
  intro y hy
  by_cases h : y = b
  · subst y
    exact he
  · exact (hs y h).elim _ _

variable [T1Space N] {b : N}
  (hs : ∀ x, p x ≠ b → Subsingleton (moduleStalk A x))

/-- The second edge map at the unique possible point of support. -/
def secondImageGermEquivOfFiber :
    moduleCohomology A 2 ≃ₗ[ℂ] moduleStalk (higherDirectImage hp A 2) b :=
  let h := discreteStalkSupport_pushforward_of_fiber hp hs
  let k := hasDiscreteStalkSupport_of_finite (finite_singleton b)
    (subsingleton_higherDirectImage_stalk_off_fiber hp hs 1)
  (LinearEquiv.ofBijective _ (bijective_moduleSecondEdge_of_subsingleton hp
    (fun q ↦ h.subsingleton_moduleCohomology (q+1))
    (k.subsingleton_moduleCohomology 1) (k.subsingleton_moduleCohomology 0))).trans
    (LinearEquiv.ofBijective _ (bijective_cohomologyZeroGerm_of_point
      (subsingleton_higherDirectImage_stalk_off_fiber hp hs 2)))

include hs in
theorem isZero_secondImage_of_fiber (hz : Subsingleton (moduleCohomology A 2)) :
    IsZero (higherDirectImage hp A 2) := by
  apply isZero_of_subsingleton_moduleStalk
  intro y
  by_cases he : y = b
  · subst y
    exact (secondImageGermEquivOfFiber hp hs).surjective.subsingleton
  · exact subsingleton_higherDirectImage_stalk_off_fiber hp hs 2 y he

end ComplexGeometry
