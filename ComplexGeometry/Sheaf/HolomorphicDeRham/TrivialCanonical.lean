module

import ComplexGeometry.Sheaf.HolomorphicDeRham.Euler
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Sheaf.HolomorphicDeRham.Cotangent
public import ComplexGeometry.Topology.Betti.Euler

/-!
# Euler comparison for surfaces with trivial canonical line
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicDeRham

open CategoryTheory Module TauCeti

open scoped TauCeti.ComplexManifold

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U V : Opens X} {x : X}
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X]

/-- On a compact Hausdorff complex surface, triviality of the canonical line makes the two outer
Euler characteristics in the holomorphic de Rham formula equal. -/
theorem eulerChar_eq_of_isTrivial (d : finrank ℂ E = 2) (h : (canonicalLine E X).IsTrivial) :
    topologicalEulerChar X = 2 * structureEulerChar E X - moduleEulerChar (cotangent E X) := by
  obtain ⟨e⟩ := (canonicalLine E X).isTrivial_iff_iso.mp h
  rw [HolomorphicDeRham.eulerChar_eq X d, ← e.holomorphicEulerChar_eq, structureEulerChar]
  ring

end ComplexGeometry.HolomorphicDeRham
