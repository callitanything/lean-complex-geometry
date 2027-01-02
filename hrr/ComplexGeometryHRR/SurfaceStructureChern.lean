module

public import ComplexGeometryHRR.StructureTodd
import AtiyahSinger.Geometry.CotangentSupport
public import ANNS.ChapterIII.SerreMetricExistence
public import AtiyahSinger.Topology.CompactManifoldPairing
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas

@[expose] public section

/-! The degree-four Todd polynomial gives the surface formula. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
open ComplexGeometry ComplexGeometry.ANNSComparison
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped ContDiff Manifold Bundle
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
/-- On a complex surface, twelve times the structure Euler characteristic
is the integral of the first Chern square plus the second Chern class. -/
theorem twelve_structure_euler_eq_chern :
    let b := pure E X e
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := ChartedSpace.secondCountable_of_sigmaCompact W X
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H 2) HT
    letI := isFiniteRank_model (H 2) HT
    let m := tangentHermitian b (Tangent.Hermitian.choose b)
    12 * (structureEulerChar E X : ℚ) =
      compactManifoldCohomologyIntegral (interleavedOrientation b)
        (singularCohomologyEvenCup ℚ X 1 1 (rationalChern HT m 1) (rationalChern HT m 1) +
          rationalChern HT m 2) := by
  let b := pure E X e
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  let := b.charted
  let := b.complex 1
  let := modelTopology (H 2) HT
  let := isFiniteRank_model (H 2) HT
  let m := tangentHermitian b (Tangent.Hermitian.choose b)
  have h := structure_euler_eq_todd E X e
  change (structureEulerChar E X : ℚ) =
    compactManifoldCohomologyIntegral (interleavedOrientation b) (toddClassComponent HT m 2) at h
  have hc := congrArg (compactManifoldCohomologyIntegral (interleavedOrientation b))
    (twelve_smul_todd_two HT m)
  rw [map_nsmul] at hc
  rw [h]
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using hc

end IndexInterop
