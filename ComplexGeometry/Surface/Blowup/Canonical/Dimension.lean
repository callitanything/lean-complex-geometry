module

import ComplexGeometry.Surface.Blowup.DirectImage.Bidiscs
import ComplexGeometry.Sheaf.Stein.PairDimension
public import ComplexGeometry.Sheaf.Coherent.Grauert
public import ComplexGeometry.Surface.Blowup.PointBlowupManifold
import ComplexGeometry.Surface.Blowup.Chart.LocalCoordinates

/-!
# A point blow-up has cohomological dimension at most one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

namespace PointBlowup

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X]

open CategoryTheory Limits

/-- In degrees at least two there is no restriction on the coherent module. -/
theorem isZero_higherDirectImage_add_two
    {A : SheafOfModules.{0} (holomorphicStructureSheaf E (PointBlowup e a))}
    (hA : IsCoherent A) (n : ℕ) :
    IsZero (higherDirectImage (contMDiff_blowdown e a) A (n+2)) := by
  let := e.symm.toLinearEquiv.finiteDimensional
  refine hA.isZero_add_two_of_steinPair _ (isProperMap_blowdown e a).isClosedMap ?_ n
  intro x
  by_cases hx : x = a
  · subst x
    right
    intro W hw
    obtain ⟨r,hr,h⟩ := exists_bidiscPair e a hw 2
    have hs (c : Bool) := steinOpen_coordinateBidisc (coord e a c)
      (fun _ hz ↦ contMDiffAt_coord e a c hz)
      (fun _ hz ↦ contMDiffAt_coord_symm e a c hz) hr (by norm_num : (0 : ℝ) < 2) (h c).1
    exact ⟨_,_,sup_le (h false).2 (h true).2,secondCountable_coordinateBidisc _ _ _,
      secondCountable_coordinateBidisc _ _ _,hs false,hs true,
      exceptional_subset_bidiscPair e a hr (by norm_num)⟩
  · exact Or.inl ⟨lift e a x,PointReplacement.preimage_singleton_of_ne hx⟩

end PointBlowup

end ComplexGeometry
