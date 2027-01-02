module
import ComplexGeometry.Surface.AlgebraicDimension.One.MatchedLiftClassVII
import ComplexGeometry.Surface.Elliptic.Classification.TwoMultipleCover
import ComplexGeometry.Manifold.PuncturedSpace.PuncturedCoverDescent
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedProjection
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import ComplexGeometry.Surface.AlgebraicDimension.One.MatchedLift
import ComplexGeometry.Surface.MinimalModel.MinimalSurface
import ComplexGeometry.Topology.Covering.Quotient.CoverSeparation
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import ComplexGeometry.Surface.Elliptic.KodairaDimension.DegreeZero

/-! # Punctured covers from matched elliptic lifts -/

public noncomputable section
open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open Module TauCeti.RiemannSurface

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

include f hq hqclosed hqsurj hf hmatch hsm hVII ha hb in
/-- A matched smooth-fiber lift yields a punctured covering of the original surface. -/
theorem hasPuncturedCover_of_matchedLift :
    letI : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [hVII.1.dimension]; decide)
    HasPuncturedCover E X := by
  let : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [hVII.1.dimension]; decide)
  let hπpair := holomorphicLiftBase_covering_of_matchedMultiplicity f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch
  let hπ := hπpair.1
  let : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) := isManifold_liftAtlas hπ.isLocalHomeomorph
  let : T2Space (HolomorphicLiftSpace E p q) := t2Space_of_coveringMap hπ
  let : CompactSpace (HolomorphicLiftSpace E p q) := compactSpace_holomorphicLiftSpace f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch
  let : ConnectedSpace (HolomorphicLiftSpace E p q) := matchedLift_connectedSpace f hq hqclosed hqsurj hf hmatch hsm
  let : Nontrivial D := hqsurj.nontrivial
  have ha' : algebraicDimension E X ≤ 1 := ha.le
  let F := matchedLift_isEllipticFibration f ha' hq hqclosed hqsurj hf hmatch hsm
  have hclass := matchedLift_classVII f hq hqclosed hqsurj hf hmatch hsm hVII ha hb
  have hempty := matchedLift_multipleFiberValues_eq_empty f ha' hq hqclosed hqsurj hf hmatch hsm
  have hlen : (multipleFiberList F.holomorphic F.surjective).length ≤ 2 := by
    have hnil : multipleFiberList F.holomorphic F.surjective = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro n hn
      obtain ⟨d,hd,_⟩ := (mem_multipleFiberList F.holomorphic F.surjective n).mp hn
      rw [hempty] at hd
      exact hd
    simp [hnil]
  have hminimal := isMinimalSurface_of_bettiNumber_eq_zero hclass.1.1.dimension hclass.2.2
  have hY := hclass.1.hasPuncturedCover_of_elliptic_two_multiples hclass.2.2 F
    (hminimal.isRelativelyMinimal _) hlen
  have hdim : 2 ≤ Module.finrank ℂ E := by rw [hVII.1.dimension]
  exact HasPuncturedCover.of_cover hπ hπpair.2 (isLocalDiffeomorph_liftAtlas hπ.isLocalHomeomorph) hdim hY
end ComplexGeometry
