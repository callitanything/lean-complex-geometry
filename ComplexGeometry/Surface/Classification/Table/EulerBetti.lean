module

public import ComplexGeometry.Surface.Classification.Table.EulerCharacteristic
public import ComplexGeometry.Topology.Betti.BettiDuality

/-!
# Low first Betti numbers and Euler vanishing
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti Module

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem two_le_eulerChar_of_firstBettiNumber_zero (d : finrank ℂ E = 2)
    (hb : firstBettiNumber X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    2 ≤ eulerChar X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  change 2 ≤ eulerChar X
  rw [surface_eulerChar d,hb]
  simp

theorem IsClassVII.eulerChar_eq_zero_iff (h : IsClassVII E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 ↔ bettiNumber X 2 = 0 := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  change eulerChar X = 0 ↔ bettiNumber X 2 = 0
  rw [h.eulerChar_eq_secondBetti,Int.natCast_eq_zero,ENat.toNat_eq_zero]
  simp [bettiNumber_ne_top_of_finiteCW]

theorem MinimalModel.steps_add_two_le_eulerChar_of_firstBettiNumber_zero
    (M : MinimalModel E X) (hb : firstBettiNumber X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (M.steps : ℤ) + 2 ≤ eulerChar X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
  change (M.steps : ℤ) + 2 ≤ eulerChar X
  rw [M.eulerChar_eq,add_comm]
  exact add_le_add_left (two_le_eulerChar_of_firstBettiNumber_zero M.finrank
    (M.firstBettiNumber_eq.symm.trans hb)) _

end ComplexGeometry
