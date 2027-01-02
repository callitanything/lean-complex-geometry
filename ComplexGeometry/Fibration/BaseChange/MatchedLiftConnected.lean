module
public import ComplexGeometry.Fibration.BaseChange.LiftFiberHomeomorph
public import ComplexGeometry.Fibration.BaseChange.MatchedLiftSubmersion
public import ComplexGeometry.Fibration.Connected.SingleRegularFiber
public import ComplexGeometry.Topology.Covering.Quotient.CoverSeparation
public import ComplexGeometry.Fibration.BaseChange.MatchedFiberCover
import ComplexGeometry.Fibration.BaseChange.MatchedLiftCompact
import ComplexGeometry.Manifold.Covering.Lift.LiftValueHolomorphic
import ComplexGeometry.Topology.Map.Connected.ProperTrace

/-! # Connected fibers of the matched lift map -/

public noncomputable section
open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open TauCeti.RiemannSurface

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D] [PreconnectedSpace D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B]
  {p : X → B} {q : D → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hqclosed : IsClosedMap q) (hqsurj : Surjective q)
  (hf : ∀ b : B, (q ⁻¹' {b}).Finite)
  (hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
    localMultiplicity q i.val = fiberMultiplicity hp hs b)
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (hc : ∀ b, IsConnected (p ⁻¹' {b}))
  (hsm : ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b}))
  (hreg : ∃ b, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))

include hp hs hq hqclosed hqsurj hf hmatch e hc hsm hreg in
/-- Matched lifts over smooth fiber supports have connected fibers and connected total space. -/
theorem holomorphicLiftValue_connected :
    let hπ := (holomorphicLiftBase_covering_of_matchedMultiplicity hp hs hq hqclosed hqsurj hf hmatch).1
    letI : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
    letI : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) := isManifold_liftAtlas hπ.isLocalHomeomorph
    (∀ d, IsConnected (holomorphicLiftValue E p q ⁻¹' {d})) ∧ ConnectedSpace (HolomorphicLiftSpace E p q) := by
  let hπ := (holomorphicLiftBase_covering_of_matchedMultiplicity hp hs hq hqclosed hqsurj hf hmatch).1
  let : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) := isManifold_liftAtlas hπ.isLocalHomeomorph
  let : T2Space (HolomorphicLiftSpace E p q) := t2Space_of_coveringMap hπ
  let : CompactSpace (HolomorphicLiftSpace E p q) := compactSpace_holomorphicLiftSpace hp hs hq hqclosed hqsurj hf hmatch
  have hval := holomorphicLiftValue_contMDiff_of_cover p q hπ
  have hvalproper : IsProperMap (holomorphicLiftValue E p q) := hval.continuous.isProperMap
  have hd := holomorphicLiftValue_submersive_of_smoothFibers hp hs hq hqclosed hf hmatch hπ e hc hsm
  obtain ⟨b,hb⟩ := hreg
  obtain ⟨d,hdq⟩ := hqsurj b
  have hm : fiberMultiplicity hp hs b = 1 := fiberMultiplicity_regular hp hs b hb
  obtain ⟨H,_⟩ := liftValue_fiber_homeomorph hp hs hq hqclosed hqsurj hf hmatch b hm d hdq
  have hone : IsConnected (holomorphicLiftValue E p q ⁻¹' {d}) := by
    rw [isConnected_iff_connectedSpace, H.connectedSpace_iff]
    exact isConnected_iff_connectedSpace.mp (hc b)
  have hall (a : D) : IsConnected (holomorphicLiftValue E p q ⁻¹' {a}) :=
    isConnected_of_regularFibers hval hvalproper (fun y _ ↦ hd y) hone a (fun y _ ↦ hd y)
  let : ConnectedSpace D := ⟨⟨d⟩⟩
  have hy : IsConnected ((holomorphicLiftValue E p q) ⁻¹' univ) :=
    isConnected_preimage_of_closedMap hvalproper.isClosedMap isConnected_univ (fun a _ ↦ hall a)
  refine ⟨hall,?_⟩
  apply connectedSpace_iff_univ.mpr
  simpa only [preimage_univ] using hy
end ComplexGeometry
