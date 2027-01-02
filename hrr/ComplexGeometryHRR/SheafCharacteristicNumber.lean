module

public import ComplexGeometryHRR.MetricIndexNumber
public import ComplexGeometryHRR.SheafOperator
public import ANNS.ChapterIII.SerreMetricExistence
import AtiyahSinger.Geometry.CotangentSupport
import AtiyahSinger.Topology.FiberBundleTopology
import AtiyahSinger.Topology.FiniteBundleTopology
public import AtiyahSinger.Topology.ChernCharacterKZero
public import AtiyahSinger.Topology.CompactManifoldPairing
public import ComplexGeometry.Sheaf.Cohomology.Euler.ModuleEulerChar
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Presentation

@[expose] public section

/-! The characteristic number is defined directly from the Chern character
and Todd class, independently of any index operator. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.FrechetOperator
open ComplexGeometry.DolCoordinates ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open TopologicalSpace IsManifold CategoryTheory
open scoped ContDiff Manifold TensorProduct Bundle
attribute [local instance] holTangentNorm holTangentNormedSpace
  t2Space_cotangent locallyCompactSpace_cotangent t2Space_fiberBundleTotal
  locallyCompactSpace_fiberBundleTotal t2Space_totalSpace locallyCompactSpace_totalSpace

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
variable {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r)
local notation "W" => EuclideanSpace ℝ (Fin (n * 2))
local notation "RT" => (TangentSpace 𝓘(ℝ, W) : X → Type)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)
local notation "ev" => euclideanModelEquiv (n := n) (r := r) 0 (fun i : Fin (n+1) ↦ evenDegree i)
local notation "od" => euclideanModelEquiv (n := n) (r := r) 0 (fun i : Fin (n+1) ↦ evenDegree i + 1)

/-- The direct characteristic number attached to a framed module. -/
def sheafCharacteristicNumber : ℚ := by
  let b := pure E X e
  let P := (framedBundle E X e N hf).data
  let g := Tangent.Hermitian.choose b
  letI := DolbeaultRealAtlas.charted b
  letI := DolbeaultRealAtlas.smooth b ∞
  letI := ChartedSpace.secondCountable_of_sigmaCompact W X
  letI := b.charted
  letI := b.complex 1
  letI := modelTopology (H n) HT
  letI := isFiniteRank_model (H n) HT
  exact compactManifoldCohomologyIntegral (interleavedOrientation b)
    (ordinaryDegree (Nat.mul_comm n 2).symm
      (cupSeries (fun j ↦ chernCharacterKZeroComponent X j (coefficient_class P))
        (toddClassComponent HT (tangentHermitian b g)) n))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
/-- The sheaf Euler characteristic equals the direct characteristic number. -/
theorem euler_eq_sheafCharacteristicNumber :
    (moduleEulerChar N : ℚ) = sheafCharacteristicNumber E X e N hf := by
  let b := pure E X e
  let P := (framedBundle E X e N hf).data
  let g := Tangent.Hermitian.choose b
  let h := P.metric_exists.some
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := b.charted
  let := b.complex 1
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  let := modelTopology (H n) HT
  let := isFiniteRank_model (H n) HT
  let := modelTopology (H r) (framedBundle E X e N hf).V
  let := coefficient_finite P
  let := complexificationTopology W RT
  let := isFiniteRank_complexification W RT
  let HH := (nonempty_continuousHermitianMetric (fun x : X ↦ ℂ ⊗[ℝ] RT x)).some
  have he := operator_sheaf_index E X e N hf g h
  have hi := dolbeault_characteristic_number b P g h ev od HH
  exact (congrArg (Int.cast : ℤ → ℚ) he.symm).trans hi

/-- The direct characteristic number does not depend on the selected
coordinate dimension or local frame rank for the same sheaf. -/
theorem sheafCharacteristicNumber_independent
    {n' r' : ℕ} (e' : E ≃L[ℂ] (Fin n' → ℂ))
    (hf' : HolomorphicModule.HasLocalFrames N r') :
    sheafCharacteristicNumber E X e N hf = sheafCharacteristicNumber E X e' N hf' :=
  (euler_eq_sheafCharacteristicNumber E X e N hf).symm.trans
    (euler_eq_sheafCharacteristicNumber E X e' N hf')

end IndexInterop
