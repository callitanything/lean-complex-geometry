module

public import ComplexGeometry.Surface.Classification.Table.EulerCharacteristic
import ComplexGeometry.Surface.MinimalModel.Cohomology
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Topology.Betti.Euler

/-!
# Transfer of Noether's equality to an arbitrary minimal model
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

open Module TauCeti

open scoped TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X)

omit [FiniteDimensional ℂ E] in
/-- On a compact connected Hausdorff complex surface, Noether's equality holds on the surface
exactly when it holds on its minimal model. The model and surface lie in `Type` as in the
canonical-square comparison. -/
theorem noether_eq_iff :
    canonicalSquare X M.minimal.dimension + topologicalEulerChar X = 12 * structureEulerChar E X ↔
      canonicalSquare M.Space M.minimal.dimension + topologicalEulerChar M.Space =
        12 * structureEulerChar E M.Space := by
  rw [M.canonicalSquare_add_eulerChar, M.structureEulerChar_eq]

end ComplexGeometry.MinimalModel
