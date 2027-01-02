module

public import ComplexGeometryHRR.SurfaceDualCharacter
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

/-! The weight-two part of a product retains its three original cup terms. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
variable (X : Type) [TopologicalSpace X]

theorem cupSeries_two (a b : ∀ j, singularCohomology ℚ X (2 * j)) :
    cupSeries a b 2 =
      singularCohomologyEvenCup ℚ X 0 2 (a 0) (b 2) +
      singularCohomologyEvenCup ℚ X 1 1 (a 1) (b 1) +
      singularCohomologyEvenCup ℚ X 2 0 (a 2) (b 0) := by
  simp [cupSeries, Fin.sum_univ_succ, add_assoc]

end IndexInterop
