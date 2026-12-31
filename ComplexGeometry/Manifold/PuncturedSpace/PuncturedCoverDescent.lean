module
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedProjection
public import ComplexGeometry.Topology.PuncturedSpace.SimplyConnected
public import ComplexGeometry.Topology.Covering.Deck.CoverTower

/-! # Descent of punctured universal covers -/

public noncomputable section
open Function Set TopologicalSpace IsManifold
open scoped Manifold ContDiff Topology
namespace ComplexGeometry

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  {π : Y → X} (hπ : IsCoveringMap π) (hs : Surjective π)
  (hd : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ π) (hE : 2 ≤ Module.finrank ℂ E)

omit [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,E) ∞ Y] in
include hπ hs hd hE in
/-- A punctured universal cover descends through a holomorphic covering. -/
theorem HasPuncturedCover.of_cover (hY : HasPuncturedCover E Y) : HasPuncturedCover E X := by
  obtain ⟨p,hp,hps,hpd⟩ := hY
  let : SimplyConnectedSpace {x : E // x ≠ 0} := simplyConnectedSpace_punctured hE
  let : LocallyPathConnectedSpace {x : E // x ≠ 0} := ChartedSpace.locallyPathConnectedSpace E _
  refine ⟨π ∘ p, (isQuotientCoveringMap_comp_deck hp hπ hps hs).isCoveringMap, hs.comp hps, ?_⟩
  intro x
  exact (hpd x).comp _ _ (hd (p x))
end ComplexGeometry
