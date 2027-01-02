module

public import ComplexGeometryHRR.UnitToddSeries
public import ComplexGeometry.LineBundle.Sheaf.LocalFrames
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
import AtiyahSinger.Geometry.CotangentSupport
import AtiyahSinger.Topology.FiberBundleTopology
import AtiyahSinger.Topology.FiniteBundleTopology
public import ANNS.ChapterIII.SerreMetricExistence
public import AtiyahSinger.Topology.CompactManifoldPairing
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas

@[expose] public section

/-! The Euler characteristic of the structure sheaf is the Todd number. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.FrechetOperator
open ComplexGeometry.DolCoordinates ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open TopologicalSpace IsManifold
open scoped ContDiff Manifold TensorProduct Bundle
attribute [local instance] holTangentNorm holTangentNormedSpace
  t2Space_cotangent locallyCompactSpace_cotangent t2Space_fiberBundleTotal
  locallyCompactSpace_fiberBundleTotal t2Space_totalSpace locallyCompactSpace_totalSpace
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
local notation "W" => EuclideanSpace ℝ (Fin (n * 2))
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The structure-sheaf Euler characteristic is the integral of the top Todd component. -/
theorem structure_euler_eq_todd :
    let b := pure E X e
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := ChartedSpace.secondCountable_of_sigmaCompact W X
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := isFiniteRank_model (H n) HT
    (structureEulerChar E X : ℚ) = compactManifoldCohomologyIntegral (interleavedOrientation b)
      (ordinaryDegree (Nat.mul_comm n 2).symm
        (toddClassComponent HT (tangentHermitian b (Tangent.Hermitian.choose b)) n)) := by
  let b := pure E X e
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := isFiniteRank_model (H n) HT
  let L := LineCocycle.trivial E X
  let P := HolBundle.ProductBundle.bundle (coordinateAtlas E X e) 1
  have h := euler_eq_actual_bundle_characteristic_number E X e L.moduleSheaf
    L.hasLocalFrames P (trivialLineProductIso E X e)
  rw [product_line_coefficient_one] at h
  change (structureEulerChar E X : ℚ) = compactManifoldCohomologyIntegral (interleavedOrientation b)
      (ordinaryDegree (Nat.mul_comm n 2).symm
        (cupSeries (fun j ↦ chernCharacterKZeroComponent X j (1 : ComplexKZero X))
          (toddClassComponent HT (tangentHermitian b (Tangent.Hermitian.choose b))) n)) at h
  rw [unit_character_cup_todd] at h
  exact h

end IndexInterop
