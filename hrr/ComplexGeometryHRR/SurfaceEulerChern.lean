module

public import ComplexGeometryHRR.SurfaceDualWeight
public import ComplexGeometryHRR.CotangentHRR
public import ComplexGeometryHRR.StructureTodd
public import ComplexGeometry.Sheaf.HolomorphicDeRham.SerreEuler
import AtiyahSinger.Geometry.CotangentSupport
public import ANNS.ChapterIII.SerreMetricExistence
public import AtiyahSinger.Topology.CompactManifoldPairing
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import ComplexGeometry.Sheaf.HolomorphicDeRham.Cotangent
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel

@[expose] public section

/-! The topological Euler characteristic equals the integral of the actual
second Chern class in the interleaved complex orientation. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.HolomorphicDeRham
open ComplexGeometry.FrechetOperator ComplexGeometry.DolCoordinates
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open TopologicalSpace IsManifold TauCeti
open scoped ContDiff Manifold TensorProduct Bundle TauCeti.ComplexManifold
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
set_option maxHeartbeats 1000000 in
/-- The original topological Euler characteristic is the second Chern number. -/
theorem surface_euler_eq_second_chern :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
    let b := pure E X e
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := ChartedSpace.secondCountable_of_sigmaCompact W X
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H 2) HT
    letI := isFiniteRank_model (H 2) HT
    (TauCeti.eulerChar X : ℚ) =
      compactManifoldCohomologyIntegral (interleavedOrientation b)
        (rationalChern HT (tangentHermitian b (Tangent.Hermitian.choose b)) 2) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
  let b := pure E X e
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  let := b.charted
  let := b.complex 1
  let := modelTopology (H 2) HT
  let := isFiniteRank_model (H 2) HT
  let P := (Tangent.bundle b).data
  let h := tangentHermitian b (Tangent.Hermitian.choose b)
  let := modelTopology (H 2) (Tangent.cotangent b).V
  let := coefficient_finite (Tangent.cotangent b).data
  let hd := (nonempty_continuousHermitianMetric (Tangent.cotangent b).V).some
  have hw := dual_characteristic_weight_two P h hd
  have hO := structure_euler_eq_todd E X e
  have hD := cotangent_euler_eq_characteristic_number E X e
  change (structureEulerChar E X : ℚ) =
    compactManifoldCohomologyIntegral (interleavedOrientation b) (toddClassComponent HT h 2) at hO
  change (moduleEulerChar (HolomorphicDeRham.cotangent E X) : ℚ) =
    compactManifoldCohomologyIntegral (interleavedOrientation b)
      (cupSeries (fun j ↦ chernCharacterKZeroComponent X j (coefficient_class (Tangent.cotangent b).data))
        (toddClassComponent HT h) 2) at hD
  have hi := congrArg (compactManifoldCohomologyIntegral (interleavedOrientation b)) hw
  simp only [map_nsmul, map_sub] at hi
  have dim : Module.finrank ℂ E = 2 := by
    simpa using e.toLinearEquiv.finrank_eq
  have he := HolomorphicDeRham.eulerChar_eq_two_structure (E := E) (X := X) dim
  rw [topologicalEulerChar_eq_eulerChar] at he
  have heQ := congrArg (Int.cast : ℤ → ℚ) he
  push_cast at heQ
  change (2 : ℕ) • compactManifoldCohomologyIntegral (interleavedOrientation b)
    (cupSeries (fun j ↦ chernCharacterKZeroComponent X j (coefficient_class (Tangent.cotangent b).data))
      (toddClassComponent HT h) 2) =
    (4 : ℕ) • compactManifoldCohomologyIntegral (interleavedOrientation b) (toddClassComponent HT h 2) -
      (2 : ℕ) • compactManifoldCohomologyIntegral (interleavedOrientation b) (rationalChern HT h 2) at hi
  rw [← hO, ← hD] at hi
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hi
  linarith

end IndexInterop
