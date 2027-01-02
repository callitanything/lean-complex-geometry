module

import ComplexGeometry.Surface.Blowup.DirectImage.Cousin
public import ComplexGeometry.Sheaf.Stein.SteinPairBasis
public import ComplexGeometry.Surface.Blowup.PointBlowupManifold
import ComplexGeometry.Surface.Blowup.Chart.LocalCoordinates
import ComplexGeometry.Surface.Blowup.DirectImage.Bidiscs

/-!
# Vanishing of the positive higher direct images of a pulled back line bundle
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

variable {ι : Type*} (L : LineCocycle E X ι)

omit [T2Space X] in
theorem hasSteinPairBasis [T1Space X] :
    HasSteinPairBasis E (blowdown e a ⁻¹' {a}) := by
  intro W hw
  obtain ⟨r,hr,h⟩ := exists_bidiscPair e a hw 3
  have hs (c : Bool) := steinOpen_coordinateBidisc (coord e a c)
    (fun _ hx ↦ contMDiffAt_coord e a c hx)
    (fun _ hz ↦ contMDiffAt_coord_symm e a c hz) hr (by norm_num : (0 : ℝ) < 3) (h c).1
  exact ⟨_,_,_,_,sup_le (h false).2 (h true).2,secondCountable_coordinateBidisc _ _ _,
    secondCountable_coordinateBidisc _ _ _,hs false,hs true,
    exceptional_subset_bidiscPair e a (by positivity : 0 < r/4) (by norm_num : (1 : ℝ) < 2),
    coordinateBidisc_mono _ (by linarith) (by norm_num),
    coordinateBidisc_mono _ (by linarith) (by norm_num),
    hasCousinSplitting e a hr (h false).1⟩

theorem isZero_higherDirectImage (n : ℕ) :
    IsZero (higherDirectImage (contMDiff_blowdown e a)
      (L.pullback (contMDiff_blowdown e a)).moduleSheaf (n+1)) := by
  let := e.symm.toLinearEquiv.finiteDimensional
  refine L.isZero_higherDirectImage_pullback _ (isProperMap_blowdown e a).isClosedMap ?_ n
  intro x
  rcases eq_or_ne x a with rfl|hx
  · exact Or.inr (hasSteinPairBasis e x)
  · exact Or.inl ⟨lift e a x,PointReplacement.preimage_singleton_of_ne hx⟩

end PointBlowup

end ComplexGeometry
