module

import ComplexGeometry.Sheaf.DirectImage.Projection.FirstImageShift
import ComplexGeometry.Sheaf.DirectImage.Curve.CurveFirstImage
import ComplexGeometry.Sheaf.DirectImage.Curve.CurveSecondImage
public import ComplexGeometry.Sheaf.Coherent.Grauert
public import ComplexGeometry.Sheaf.Cohomology.Euler.ModuleEulerChar
import ComplexGeometry.Sheaf.Module.Curve.CurveHigherVanishing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Euler characteristic of a coherent module over a compact curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)} [CompactSpace B]

open Module
variable (hA : IsCoherent A) (hpr : IsProperMap p)
  (hz : ∀ q : ℕ, 2 ≤ q → IsZero (ComplexGeometry.higherDirectImage hp A q))

include hA hpr hz

theorem IsCoherent.subsingleton_above_two_of_curve (q : ℕ) (hq : 3 ≤ q) :
    Subsingleton (moduleCohomology A q) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hq
  have := (hA.higherDirectImage hp hpr 1).subsingleton_cohomology_curve (n+2) (by omega)
  exact (higherCohomologyFirstImageEquiv hp
    (fun k ↦ (hA.directImage hp hpr).subsingleton_cohomology_curve (k+2) (by omega))
    hz (n+1)).injective.subsingleton

/-- The Euler characteristic as the difference of the Euler characteristics
of the two direct images, including all contributions from singular fibers. -/
theorem IsCoherent.moduleEulerChar_of_curve :
    moduleEulerChar A = moduleEulerChar ((holomorphicPushforward hp).obj A) -
      moduleEulerChar (ComplexGeometry.higherDirectImage hp A 1) := by
  have h₂ := hA.secondDirectImageEquiv_curve hp hpr (hz 2 le_rfl)
  rw [moduleEulerChar_eq_sum (hA.subsingleton_above_two_of_curve hp hpr hz),
    (hA.directImage hp hpr).moduleEulerChar_eq_index01_curve,
    (hA.higherDirectImage hp hpr 1).moduleEulerChar_eq_index01_curve]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    (modulePushforwardZero hp A).finrank_eq,hA.finrank_first_curve hp hpr,h₂.finrank_eq,
    Nat.cast_add,moduleIndex01]
  ring

end ComplexGeometry
