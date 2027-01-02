module

import ComplexGeometry.LineBundle.Canonical.Basic
import ComplexGeometry.LineBundle.Section.Trace
public import ComplexGeometry.Manifold.Canonical.Section.Power
public import ComplexGeometry.Topology.Connectedness.ConnectedTrace
import ComplexGeometry.Topology.Connectedness.TraceConnected

/-!
# Path connectivity of the nonvanishing locus of a canonical power
-/

public section

open Set
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [ConnectedSpace M] {m : ℤ} {f : M → ℂ}

theorem hasConnectedTrace_nonzero_canonicalPower
    (hf : f ∈ canonicalPower E M m) (hn : f ≠ 0) :
    HasConnectedTrace {x | f x ≠ 0} := by
  let L := (canonicalLine E M).power m
  let s : L.sections := ⟨f, hf⟩
  exact LineCocycle.hasConnectedTrace_nonzero (s := s) (fun h ↦ hn (congrArg Subtype.val h))

theorem isPathConnected_nonzero_canonicalPower
    (hf : f ∈ canonicalPower E M m) (hn : f ≠ 0) :
    IsPathConnected {x | f x ≠ 0} :=
  isPathConnected_iff_pathConnectedSpace.mpr
    (hasConnectedTrace_nonzero_canonicalPower hf hn).pathConnected

end ComplexGeometry
