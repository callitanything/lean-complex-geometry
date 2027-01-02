module

public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomologyEquiv
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# First Betti numbers across universes

The original homeomorphism invariance theorem remains valid without connectedness
when both spaces belong to one universe. For spaces in different universes,
path connectedness gives an equivalence of their first integral homology groups.
-/

public section

namespace ComplexGeometry

universe u v

/-- Homeomorphic path connected spaces have the same first Betti number,
even when their underlying types belong to different universes. -/
theorem firstBettiNumber_eq_of_homeomorph_of_pathConnected {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] (h : Nonempty (X ≃ₜ Y)) :
    firstBettiNumber X = firstBettiNumber Y := by
  obtain ⟨e⟩ := h
  let : PathConnectedSpace Y := e.pathConnectedSpace
  let x : X := Classical.choice inferInstance
  exact bettiNumber_eq_of_equiv X (FirstHomology.homotopyEquiv e.toHomotopyEquiv x)

end ComplexGeometry
