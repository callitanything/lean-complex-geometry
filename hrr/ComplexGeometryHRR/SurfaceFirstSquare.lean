module

public import ComplexGeometryHRR.SurfaceEulerChern
public import ComplexGeometryHRR.SurfaceStructureChern
import AtiyahSinger.Geometry.CotangentSupport
public import ANNS.ChapterIII.SerreMetricExistence
public import AtiyahSinger.Topology.CompactManifoldPairing
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel

@[expose] public section

/-! The first Chern square as a combination of two Euler characteristics. -/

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
/-- Remove the second Chern class from the Todd number of a surface. -/
theorem surface_euler_difference :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
    let b := pure E X e
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := ChartedSpace.secondCountable_of_sigmaCompact W X
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H 2) HT
    letI := isFiniteRank_model (H 2) HT
    let m := tangentHermitian b (Tangent.Hermitian.choose b)
    12 * (structureEulerChar E X : ℚ) - (TauCeti.eulerChar X : ℚ) =
      compactManifoldCohomologyIntegral (interleavedOrientation b)
        (singularCohomologyEvenCup ℚ X 1 1 (rationalChern HT m 1) (rationalChern HT m 1)) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
  let b := pure E X e
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  let := b.charted
  let := b.complex 1
  let := modelTopology (H 2) HT
  let := isFiniteRank_model (H 2) HT
  let m := tangentHermitian b (Tangent.Hermitian.choose b)
  have ht := twelve_structure_euler_eq_chern E X e
  have he := surface_euler_eq_second_chern E X e
  dsimp only at ht he ⊢
  rw [ht, he, map_add, add_sub_cancel_right]

end IndexInterop
