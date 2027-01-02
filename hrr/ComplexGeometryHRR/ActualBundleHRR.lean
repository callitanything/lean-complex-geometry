module

public import ComplexGeometryHRR.CoefficientSheafIso
import AtiyahSinger.Geometry.CotangentSupport
import AtiyahSinger.Topology.FiberBundleTopology
import AtiyahSinger.Topology.FiniteBundleTopology
public import ANNS.ChapterIII.SerreMetricExistence
public import AtiyahSinger.Topology.ChernCharacterKZero
public import AtiyahSinger.Topology.CompactManifoldPairing
public import ComplexGeometry.Sheaf.Cohomology.Euler.ModuleEulerChar
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Presentation

@[expose] public section

/-! Replace the recovered coefficient by an actual holomorphic bundle whose
section sheaf is identified with the specified module. -/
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
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
variable {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r)
variable {s : ℕ} {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H s) V)]
  (P : HolBundle.Presentation (coordinateAtlas E X e) V s)
  (hP : changeBase E X e N ≅ P.sheaf)
local notation "W" => EuclideanSpace ℝ (Fin (n * 2))
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

include hP in
/-- The recovered bundle and the given bundle have the same coefficient class. -/
theorem framed_coefficient_eq_actual :
    coefficient_class (framedBundle E X e N hf).data = coefficient_class P :=
  coefficient_class_of_sheafIso (framedBundle E X e N hf).data P
    ((framedBundleIso E X e N hf).symm.trans hP)

include hf hP in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The module Euler characteristic is the characteristic number of the
specified holomorphic bundle itself, using the interleaved orientation and a chosen
Hermitian metric on the tangent bundle. -/
theorem euler_eq_actual_bundle_characteristic_number :
    let b := pure E X e
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := ChartedSpace.secondCountable_of_sigmaCompact W X
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := isFiniteRank_model (H n) HT
    (moduleEulerChar N : ℚ) = compactManifoldCohomologyIntegral (interleavedOrientation b)
      (ordinaryDegree (Nat.mul_comm n 2).symm
        (cupSeries (fun j ↦ chernCharacterKZeroComponent X j (coefficient_class P))
          (toddClassComponent HT (tangentHermitian b (Tangent.Hermitian.choose b))) n)) := by
  let b := pure E X e
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := isFiniteRank_model (H n) HT
  have hc := framed_coefficient_eq_actual E X e N hf P hP
  have hs := euler_eq_sheafCharacteristicNumber E X e N hf
  change (moduleEulerChar N : ℚ) = compactManifoldCohomologyIntegral (interleavedOrientation b)
      (ordinaryDegree (Nat.mul_comm n 2).symm
        (cupSeries (fun j ↦ chernCharacterKZeroComponent X j
          (coefficient_class (framedBundle E X e N hf).data))
          (toddClassComponent HT (tangentHermitian b (Tangent.Hermitian.choose b))) n)) at hs
  rw [hc] at hs
  exact hs

end IndexInterop
