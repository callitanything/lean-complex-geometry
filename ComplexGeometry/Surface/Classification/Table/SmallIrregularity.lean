module

import ComplexGeometry.Surface.Classification.Table.GeneralTypeBetti
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.GeneralType
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Fibration.SurfaceFiber.SurfaceBetti
import ComplexGeometry.Sheaf.Comparison.Real.IrregularityBound
import ComplexGeometry.Topology.Betti.BettiDuality

/-!
# Consequences of nonpositive topological Euler number in small irregularity
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X)

include hm h in
/-- The numerical restrictions precede the construction of a map to a curve. -/
theorem IsMinimalSurface.small_irregularity_of_eulerChar_nonpos
    (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X ≤ 0 →
    finrank ℂ (holomorphicCohomology E X 1) = 1 ∧ firstBettiNumber X = 2 ∧
    bettiNumber X 2 ≤ 2 := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  intro he
  have hl := hm.eulerChar_lower_bound_of_generalType h
  have hn : 2 ≤ (firstBettiNumber X).toNat := by omega
  have hb : 2 ≤ firstBettiNumber X := by
    have hh : ((2 : ℕ) : ℕ∞) ≤ ((firstBettiNumber X).toNat : ℕ∞) := Nat.cast_le.mpr hn
    simpa only [Nat.cast_ofNat,ENat.natCast_toNat (bettiNumber_ne_top_of_finiteCW X 1)] using
      (show ((2 : ℕ) : ℕ∞) ≤ ((bettiNumber X 1).toNat : ℕ∞) from hh)
  have hu : firstBettiNumber X ≤ ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) :=
    firstBetti_le_twice_irregularity E X
  have hq' : finrank ℂ (holomorphicCohomology E X 1) = 1 := by
    rcases Nat.eq_zero_or_pos (finrank ℂ (holomorphicCohomology E X 1)) with h₀|h₁
    · have hc := hb.trans hu
      norm_num [h₀] at hc
    · omega
  have h₁ : firstBettiNumber X = 2 := le_antisymm (by simpa [hq'] using hu) hb
  refine ⟨hq',h₁,?_⟩
  change eulerChar X ≤ 0 at he
  rw [← topologicalEulerChar_eq_eulerChar X, surface_eulerChar hm.dimension,h₁] at he
  norm_num at he
  have hc : ((bettiNumber X 2).toNat : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := Nat.cast_le.mpr he
  simpa [ENat.natCast_toNat (bettiNumber_ne_top_of_finiteCW X 2)] using hc

end ComplexGeometry
