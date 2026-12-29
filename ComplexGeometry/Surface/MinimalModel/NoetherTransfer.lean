module

public import ComplexGeometry.Surface.Classification.Table.EulerCharacteristic
public import ComplexGeometry.Surface.MinimalModel.Cohomology

/-!
# Transfer of Noether's equality to an arbitrary minimal model
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

open Module TauCeti

open scoped TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X)

/-- The topological contribution from each exceptional curve cancels the
change in the canonical square. -/
theorem noether_eq_iff :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    canonicalSquare X M.finrank + eulerChar X = 12 * structureEulerChar E X ↔
      canonicalSquare M.Space M.finrank + eulerChar M.Space = 12 * structureEulerChar E M.Space := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
  change canonicalSquare X M.finrank + eulerChar X = 12 * structureEulerChar E X ↔
    canonicalSquare M.Space M.finrank + eulerChar M.Space = 12 * structureEulerChar E M.Space
  rw [M.canonicalSquare_add_eulerChar, M.structureEulerChar_eq]

end ComplexGeometry.MinimalModel
