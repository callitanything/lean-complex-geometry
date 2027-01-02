module
public import ComplexGeometry.Surface.AlgebraicDimension.One.MatchedLift
public import ComplexGeometry.Surface.AlgebraicDimension.One.ClassVIICover
public import ComplexGeometry.Fibration.BaseChange.MatchedFiberCover
public import ComplexGeometry.Manifold.Covering.Lift.LiftAtlas
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
import ComplexGeometry.Topology.Covering.Quotient.CoverSeparation

/-! # Class VII for the matched lift covering -/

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
  (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hqclosed : IsClosedMap q) (hqsurj : Surjective q)
  (hf : ∀ b : B, (q ⁻¹' {b}).Finite)
  (hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
    localMultiplicity q i.val = fiberMultiplicity f.holomorphic f.surjective b)
  (hsm : ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b}))
  (hVII : IsClassVII E X) (ha : algebraicDimension E X = 1) (hb : bettiNumber X 2 = 0)

omit [CompactSpace D] in
include f hq hqclosed hqsurj hf hmatch hsm hVII ha hb in
/-- The matched lift space remains class VII with vanishing second Betti number. -/
theorem matchedLift_classVII :
    let hπ := (holomorphicLiftBase_covering_of_matchedMultiplicity f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch).1
    letI : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
    letI : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) := isManifold_liftAtlas hπ.isLocalHomeomorph
    letI : T2Space (HolomorphicLiftSpace E p q) := t2Space_of_coveringMap hπ
    letI : CompactSpace (HolomorphicLiftSpace E p q) := compactSpace_holomorphicLiftSpace f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch
    letI : ConnectedSpace (HolomorphicLiftSpace E p q) := matchedLift_connectedSpace f hq hqclosed hqsurj hf hmatch hsm
    IsClassVII E (HolomorphicLiftSpace E p q) ∧ algebraicDimension E (HolomorphicLiftSpace E p q) = 1 ∧
      bettiNumber (HolomorphicLiftSpace E p q) 2 = 0 := by
  let hπ := (holomorphicLiftBase_covering_of_matchedMultiplicity f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch).1
  let : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) := isManifold_liftAtlas hπ.isLocalHomeomorph
  let : T2Space (HolomorphicLiftSpace E p q) := t2Space_of_coveringMap hπ
  let : CompactSpace (HolomorphicLiftSpace E p q) := compactSpace_holomorphicLiftSpace f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch
  let : ConnectedSpace (HolomorphicLiftSpace E p q) := matchedLift_connectedSpace f hq hqclosed hqsurj hf hmatch hsm
  exact classVII_cover_of_algebraicDimension_one hVII ha hb (isLocalDiffeomorph_liftAtlas hπ.isLocalHomeomorph)
end ComplexGeometry
