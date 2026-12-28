module

public import ComplexGeometry.Topology.Period.Character.CharacterPotential
public import ComplexGeometry.Manifold.Topology.SimplyConnectedOpen
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Universal coverings and characters on manifolds

Only topological charts with a normed real model are needed.
-/

public section

open Function Set

namespace ComplexGeometry

universe u

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type u} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]

include E

theorem exists_universalCover_of_real_model :
    ∃ (T : Type u) (_ : TopologicalSpace T) (_ : SimplyConnectedSpace T)
      (_ : LocallyPathConnectedSpace T) (p : T → X), IsQuotientCoveringMap p (deck p) := by
  let := ChartedSpace.locallyPathConnectedSpace E X
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  exact exists_universalCover (exists_simplyConnected_open_of_real_model E)

theorem hasPeriodPotential_of_real_model {R : Type*} [AddCommGroup R]
    (L : FirstHomology X →+ R) : HasPeriodPotential L := by
  let := ChartedSpace.locallyPathConnectedSpace E X
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  exact hasPeriodPotential_of_simplyConnected_opens (exists_simplyConnected_open_of_real_model E) L

end ComplexGeometry
