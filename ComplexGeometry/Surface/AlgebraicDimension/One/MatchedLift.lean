module
public import ComplexGeometry.Fibration.BaseChange.MatchedLiftConnected
public import ComplexGeometry.Surface.AlgebraicDimension.One.EllipticFactor
public import ComplexGeometry.Manifold.Meromorphic.CoverDimension
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberValues
public import ComplexGeometry.Fibration.BaseChange.MatchedFiberCover
public import ComplexGeometry.Fibration.BaseChange.MatchedLiftCompact
public import ComplexGeometry.Manifold.Covering.Lift.LiftAtlas
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
import ComplexGeometry.Fibration.BaseChange.MatchedLiftSubmersion
import ComplexGeometry.Manifold.Covering.Lift.LiftValueHolomorphic
import ComplexGeometry.Topology.Covering.Quotient.CoverSeparation

/-! # Elliptic fibrations from matched lift coverings -/

public noncomputable section
open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open TauCeti.RiemannSurface

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D] [CompactSpace D] [ConnectedSpace D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B]
  {p : X → B} {q : D → B} (f : IsEllipticFibration E p)
  (ha : algebraicDimension E X ≤ 1)
  (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hqclosed : IsClosedMap q) (hqsurj : Surjective q)
  (hf : ∀ b : B, (q ⁻¹' {b}).Finite)
  (hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
    localMultiplicity q i.val = fiberMultiplicity f.holomorphic f.surjective b)
  (hsm : ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b}))

include f ha hq hqclosed hqsurj hf hmatch hsm in
/-- Matched lifts of an elliptic fibration in algebraic dimension at most one are elliptic. -/
theorem matchedLift_isEllipticFibration :
    let hπ := (holomorphicLiftBase_covering_of_matchedMultiplicity f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch).1
    letI : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
    letI : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) := isManifold_liftAtlas hπ.isLocalHomeomorph
    IsEllipticFibration E (holomorphicLiftValue E p q) := by
  let hπ := (holomorphicLiftBase_covering_of_matchedMultiplicity f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch).1
  let : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) := isManifold_liftAtlas hπ.isLocalHomeomorph
  let : T2Space (HolomorphicLiftSpace E p q) := t2Space_of_coveringMap hπ
  let : CompactSpace (HolomorphicLiftSpace E p q) := compactSpace_holomorphicLiftSpace f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch
  obtain ⟨e,b,hb,_,_⟩ := f.exists_regularFiber
  have hconn := holomorphicLiftValue_connected f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch e f.connected hsm ⟨b,hb⟩
  let : ConnectedSpace (HolomorphicLiftSpace E p q) := hconn.2
  have ha' : algebraicDimension E (HolomorphicLiftSpace E p q) ≤ 1 := by
    rw [algebraicDimension_eq_of_compact_localDiffeomorph (isLocalDiffeomorph_liftAtlas hπ.isLocalHomeomorph)]
    exact ha
  exact isEllipticFibration_of_algebraicDimension_le_one f.dimension ha'
    (holomorphicLiftValue_contMDiff_of_cover p q hπ) hconn.1

omit [CompactSpace D] in
include f hq hqclosed hqsurj hf hmatch hsm in
/-- The matched lift space is connected. -/
theorem matchedLift_connectedSpace : ConnectedSpace (HolomorphicLiftSpace E p q) := by
  obtain ⟨e,b,hb,_,_⟩ := f.exists_regularFiber
  exact (holomorphicLiftValue_connected f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch e f.connected hsm ⟨b,hb⟩).2

include f ha hq hqclosed hqsurj hf hmatch hsm in
/-- The matched lift fibration has no multiple fibers. -/
theorem matchedLift_multipleFiberValues_eq_empty :
    let hπ := (holomorphicLiftBase_covering_of_matchedMultiplicity f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch).1
    letI : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
    letI : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) := isManifold_liftAtlas hπ.isLocalHomeomorph
    letI : T2Space (HolomorphicLiftSpace E p q) := t2Space_of_coveringMap hπ
    letI : CompactSpace (HolomorphicLiftSpace E p q) := compactSpace_holomorphicLiftSpace f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch
    letI : ConnectedSpace (HolomorphicLiftSpace E p q) := matchedLift_connectedSpace f hq hqclosed hqsurj hf hmatch hsm
    letI : Nontrivial D := hqsurj.nontrivial
    let F := matchedLift_isEllipticFibration f ha hq hqclosed hqsurj hf hmatch hsm
    multipleFiberValues F.holomorphic F.surjective = ∅ := by
  let hπ := (holomorphicLiftBase_covering_of_matchedMultiplicity f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch).1
  let : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) := isManifold_liftAtlas hπ.isLocalHomeomorph
  let : T2Space (HolomorphicLiftSpace E p q) := t2Space_of_coveringMap hπ
  let : CompactSpace (HolomorphicLiftSpace E p q) := compactSpace_holomorphicLiftSpace f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch
  let : ConnectedSpace (HolomorphicLiftSpace E p q) := matchedLift_connectedSpace f hq hqclosed hqsurj hf hmatch hsm
  let : Nontrivial D := hqsurj.nontrivial
  let F := matchedLift_isEllipticFibration f ha hq hqclosed hqsurj hf hmatch hsm
  obtain ⟨e,_,_,_,_⟩ := f.exists_regularFiber
  have hd := holomorphicLiftValue_submersive_of_smoothFibers f.holomorphic f.surjective hq hqclosed hf hmatch hπ e f.connected hsm
  ext d
  simp only [mem_empty_iff_false, iff_false]
  intro hdmem
  obtain ⟨y,hy,_⟩ := multipleFiberValues_subset_criticalValues F.holomorphic F.surjective hdmem
  exact hy (hd y)
end ComplexGeometry
