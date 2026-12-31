module

public import ComplexGeometry.Surface.Classification.Table.EnriquesCover
public import ComplexGeometry.Surface.Classification.Table.BettiEuler

/-!
# Numerical equivalences for the two torsion rows with vanishing first Betti number
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

omit [FiniteDimensional ℂ E] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- In particular this provides a component on which to use the preceding
comparisons, without having to supply a frame as an extra hypothesis. -/
theorem IsEnriquesSurface.exists_double_root (h : IsEnriquesSurface E X) :
    ∃ (s : canonicalPower E X (2 : ℕ)) (hs : ∀ x, s.val x ≠ 0),
      Nonempty (CanonicalRoot s (by decide : 0 < 2) hs) := by
  obtain ⟨g, hg, hs⟩ := mem_trivialDegrees_iff.mp
    ((mem_trivialDegrees_iff_order_dvd E X ((2 : ℕ) : ℤ)).mpr (by rw [h.2.2]))
  have := h.1.connected
  exact ⟨⟨g, hg⟩, hs, inferInstance⟩


end ComplexGeometry
