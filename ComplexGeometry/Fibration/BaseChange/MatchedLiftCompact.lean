module
import ComplexGeometry.Fibration.BaseChange.LiftFiniteFibers
import ComplexGeometry.Topology.Covering.Components.FiniteCoverCompact
public import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLiftGerms
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import ComplexGeometry.Fibration.BaseChange.MatchedFiberCover

/-! # Compactness of the matched lift covering -/

public noncomputable section
open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open TauCeti.RiemannSurface

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B]
  {p : X → B} {q : D → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hqclosed : IsClosedMap q) (hqsurj : Surjective q)
  (hf : ∀ b : B, (q ⁻¹' {b}).Finite)
  (hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
    localMultiplicity q i.val = fiberMultiplicity hp hs b)

include hp hs hq hqclosed hqsurj hf hmatch in
/-- The germ space of matched finite covers is compact over a compact connected base. -/
theorem compactSpace_holomorphicLiftSpace : CompactSpace (HolomorphicLiftSpace E p q) := by
  let b : B := Classical.choice inferInstance
  obtain ⟨x,_⟩ := hs b
  let : Nonempty X := ⟨x⟩
  let : ConnectedSpace X := ⟨⟨x⟩⟩
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨hπ,hπsurj⟩ := holomorphicLiftBase_covering_of_matchedMultiplicity hp hs hq hqclosed hqsurj hf hmatch
  obtain ⟨y,_⟩ := hπsurj x
  exact compactSpace_of_covering_finite_fiber hπ y
    (finite_holomorphicLiftBase_fiber hp hs hq hqclosed hf hmatch (holomorphicLiftBase E p q y))
end ComplexGeometry
