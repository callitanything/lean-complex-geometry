module

import ComplexGeometry.Sheaf.HolomorphicDeRham.Euler
import ComplexGeometry.LineBundle.Cohomology.SerreEuler
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Sheaf.HolomorphicDeRham.Cotangent
public import ComplexGeometry.Topology.Betti.Euler
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.ReduceModChar

/-! # The Euler characteristic of a compact complex surface -/

public noncomputable section

open Module IsManifold TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace ComplexGeometry.HolomorphicDeRham

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X]

/-- On a compact Hausdorff complex surface, the topological Euler characteristic is twice the
structure-sheaf Euler characteristic minus that of the cotangent sheaf. The model and manifold
lie in `Type`, matching the current sheaf-cohomology comparison. -/
theorem eulerChar_eq_two_structure (d : finrank ℂ E = 2) :
    topologicalEulerChar X = 2 * structureEulerChar E X - moduleEulerChar (cotangent E X) := by
  have h := canonical_holomorphicEulerChar (E := E) (X := X)
  rw [d] at h
  norm_num at h
  rw [eulerChar_eq X d, h]
  ring

end ComplexGeometry.HolomorphicDeRham
