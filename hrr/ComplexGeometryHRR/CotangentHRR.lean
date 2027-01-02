module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.SheafIso
public import ComplexGeometry.Sheaf.HolomorphicForm.DegreeOne
public import ComplexGeometryHRR.ActualBundleHRR
public import ComplexGeometry.Sheaf.HolomorphicDeRham.LocalFrame
import AtiyahSinger.Geometry.CotangentSupport
import AtiyahSinger.Topology.FiberBundleTopology
import AtiyahSinger.Topology.FiniteBundleTopology
public import ANNS.ChapterIII.SerreMetricExistence
public import AtiyahSinger.Topology.ChernCharacterKZero
public import AtiyahSinger.Topology.CompactManifoldPairing
public import ComplexGeometry.Sheaf.Cohomology.Euler.ModuleEulerChar

@[expose] public section

/-! HRR for the original cotangent sheaf uses the actual dual tangent bundle. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.HolomorphicDeRham
open ComplexGeometry.FrechetOperator ComplexGeometry.DolCoordinates
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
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
omit [T2Space X] [CompactSpace X] in
/-- The original cotangent sheaf and the section sheaf of the actual
ANNS holomorphic cotangent bundle agree over the transferred atlas. The
isomorphism passes through holomorphic forms of degree one. -/
def cotangentSheafIso :
    changeBase E X e (HolomorphicDeRham.cotangent E X) ≅
      (Tangent.cotangent (pure E X e)).data.sheaf :=
  (SheafOfModules.restrictScalars (structureIso E X e).hom).mapIso (HolomorphicForm.oneIso E X) ≪≫
    (omegaIso E X e 1).symm ≪≫ Tangent.omegaOne (pure E X e)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original one-form Euler characteristic has the characteristic
number of the holomorphic dual of the actual tangent bundle. -/
theorem cotangent_euler_eq_characteristic_number :
    let b := pure E X e
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := ChartedSpace.secondCountable_of_sigmaCompact W X
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := isFiniteRank_model (H n) HT
    (moduleEulerChar (HolomorphicDeRham.cotangent E X) : ℚ) =
      compactManifoldCohomologyIntegral (interleavedOrientation b)
        (ordinaryDegree (Nat.mul_comm n 2).symm
          (cupSeries (fun j ↦ chernCharacterKZeroComponent X j
            (coefficient_class (Tangent.cotangent b).data))
            (toddClassComponent HT (tangentHermitian b (Tangent.Hermitian.choose b))) n)) := by
  let b := pure E X e
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := isFiniteRank_model (H n) HT
  exact euler_eq_actual_bundle_characteristic_number E X e (HolomorphicDeRham.cotangent E X)
    (HolomorphicDeRham.hasLocalFrames E X) (Tangent.cotangent b).data (cotangentSheafIso E X e)

end IndexInterop
