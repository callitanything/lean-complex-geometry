module

import ComplexGeometry.Manifold.Modification.FiniteCenterCanonical
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.RingPullback
public import ComplexGeometry.Manifold.Modification.FiniteCenterModification

/-!
# Transport of nonzero pluricanonical sections through modifications with finite center
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace IsModificationOffFinite

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [T1Space Y] {p : X → Y} (hp : IsModificationOffFinite E p)

include hp

theorem existsUnique_pluricanonicalSection (hd : 2 ≤ Module.finrank ℂ E) {m : ℕ}
    (s : ((canonicalLine E X).power (m : ℤ)).sections) :
    ∃! t : ((canonicalLine E Y).power (m : ℤ)).sections,
      pluricanonicalPullback hp.holomorphic m t = s :=
  (hp.pluricanonicalPullback_bijective hd m).existsUnique s

theorem exists_nonzero_pluricanonicalSection (hd : 2 ≤ Module.finrank ℂ E) {m : ℕ}
    {s : ((canonicalLine E X).power (m : ℤ)).sections} (hs : s ≠ 0) :
    ∃ t : ((canonicalLine E Y).power (m : ℤ)).sections, t ≠ 0 := by
  obtain ⟨t,ht,_⟩ := hp.existsUnique_pluricanonicalSection hd s
  exact ⟨t,fun h ↦ hs (ht.symm.trans (by rw [h]; exact map_zero _))⟩

end IsModificationOffFinite

end ComplexGeometry
