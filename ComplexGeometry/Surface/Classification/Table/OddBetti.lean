module

import ComplexGeometry.Surface.MinimalModel.Square
public import ComplexGeometry.Surface.Classification.Table.Membership
import ComplexGeometry.Sheaf.Comparison.Real.IrregularityBound
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Surface.MinimalModel.Invariants

/-!
# Nonpositive square with odd first Betti number
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped ENat

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- It suffices to test the lower bound for real periods on the line
in question. The reverse inequality holds on every compact connected
complex manifold. -/
theorem LineCocycle.self_nonpos_of_odd_of_periods {ι : Type*} (L : LineCocycle E X ι)
    {d : finrank ℂ E = 2} (ho : Odd (firstBettiNumber X).toNat)
    (hp : 0 < L.intersectionNumber d L →
      ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    L.intersectionNumber d L ≤ 0 := by
  refine le_of_not_gt fun hn ↦ ?_
  have he : firstBettiNumber X = ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) :=
    le_antisymm (firstBetti_le_twice_irregularity E X) (hp hn)
  rw [he, ENat.toNat_natCast] at ho
  obtain ⟨n,hn⟩ := ho
  omega

theorem IsClassVII.canonicalSquare_nonpos_of_periods (h : IsClassVII E X)
    (hp : 0 < canonicalSquare X h.1.dimension →
      ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    canonicalSquare X h.1.dimension ≤ 0 := by
  apply (canonicalLine E X).self_nonpos_of_odd_of_periods _ hp
  rw [h.2.2]
  exact ⟨0,by norm_num⟩

theorem MinimalModel.canonicalSquare_le_neg_steps_of_classVII_of_periods
    (M : MinimalModel E X) (hv : M.HasClass .classVII)
    (hp : 0 < canonicalSquare M.Space M.finrank →
      ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞) ≤
        firstBettiNumber M.Space) :
    canonicalSquare X M.finrank ≤ -(M.steps : ℤ) := by
  have he := (show IsClassVII E M.Space from hv).canonicalSquare_nonpos_of_periods hp
  rw [M.canonicalSquare_eq] at he
  omega

end ComplexGeometry
