module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Bound.Init

/-! # Proper local homeomorphisms are coverings -/

public section

open Set

namespace ComplexGeometry

/-- A proper local homeomorphism with Hausdorff domain is a covering map. -/
theorem isCoveringMap_of_proper_localHomeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    {f : X → Y} (hf : IsProperMap f) (hl : IsLocalHomeomorph f) :
    IsCoveringMap f := by
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  apply hf.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro y hy
    apply (hf.isCompact_preimage isCompact_singleton).finite
    apply IsDiscrete.of_openPartialHomeomorph f subset_rfl
    intro e he
    obtain ⟨φ, hφ, hφf⟩ := hl e
    exact ⟨φ, hφ, hφf.symm⟩
  · exact hl.isLocalHomeomorphOn

end ComplexGeometry
