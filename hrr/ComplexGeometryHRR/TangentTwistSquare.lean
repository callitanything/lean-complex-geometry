module

public import ComplexGeometryHRR.RankTwoDeterminant
public import ComplexGeometryHRR.SurfaceEvenIntersection
import AtiyahSinger.Geometry.CotangentSupport
public import ANNS.ChapterIII.SerreMetricExistence
public import AtiyahSinger.Topology.CompactManifoldPairing
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

@[expose] public section

/-! Relate a rank-two dual twist of the tangent bundle to the given intersection pairing. -/

noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ComplexGeometry ComplexGeometry.ANNSComparison
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open TopologicalSpace IsManifold TauCeti
open scoped ContDiff Manifold Bundle TauCeti.ComplexManifold
attribute [local instance] holTangentNorm holTangentNormedSpace
  t2Space_cotangent locallyCompactSpace_cotangent t2Space_fiberBundleTotal
  locallyCompactSpace_fiberBundleTotal t2Space_totalSpace locallyCompactSpace_totalSpace
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X]
variable (e : E ≃L[ℂ] (Fin 2 → ℂ))
local notation "W" => EuclideanSpace ℝ (Fin (2 * 2))
local notation "HT" => (TangentSpace 𝓘(ℂ, H 2) : X → Type)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Any line twisting a rank-two tangent class to its dual has the same
rational first Chern square as the tangent bundle. -/
theorem tangent_twist_square {ι : Type*} (K : LineCocycle E X ι)
    (ht : let b := pure E X e
          coefficient_class (Tangent.bundle b).data * cocycleKClass K =
            coefficient_class (Tangent.cotangent b).data) (d : Module.finrank ℂ E = 2) :
    let b := pure E X e
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := ChartedSpace.secondCountable_of_sigmaCompact W X
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H 2) HT
    letI := isFiniteRank_model (H 2) HT
    let m := tangentHermitian b (Tangent.Hermitian.choose b)
    compactManifoldCohomologyIntegral (interleavedOrientation b)
      (singularCohomologyEvenCup ℚ X 1 1 (rationalChern HT m 1) (rationalChern HT m 1)) =
      (surfaceMultiplier : ℚ) * (K.intersectionNumber d K : ℚ) := by
  let b := pure E X e
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  let := b.charted
  let := b.complex 1
  let := modelTopology (H 2) HT
  let := isFiniteRank_model (H 2) HT
  let m := tangentHermitian b (Tangent.Hermitian.choose b)
  have hk : singularCohomologyRationalization X 2 (indexChern K) = -rationalChern HT m 1 :=
    twist_line_eq_neg_first (Tangent.bundle b).data K m ht
  have hp := even_intersection d e K K
  dsimp only at hp ⊢
  rw [hk] at hp
  simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hp

end IndexInterop
