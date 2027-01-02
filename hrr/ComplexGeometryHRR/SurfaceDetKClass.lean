module

public import ComplexGeometryHRR.SurfaceDetGlobalIso
public import AtiyahSinger.Topology.BundleTensorKZero
public import ANNS.ChapterIII.TangentBundleObject
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas

@[expose] public section

/-! The local determinant pairing agrees with the preferred pointwise pairing. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ComplexGeometry ComplexGeometry.ANNSComparison
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open TopologicalSpace IsManifold
open scoped ContDiff Manifold Matrix TensorProduct Bundle Topology
attribute [local instance] holTangentNorm holTangentNormedSpace normOnFiber scalarsOnFiber tensorTopology isFiniteRank_tensor isFiniteRank_pullback
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable (e : E ≃L[ℂ] (Fin 2 → ℂ))
local notation "HT" => (TangentSpace 𝓘(ℂ, H 2) : X → Type)

variable [T2Space X] [CompactSpace X]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The cotangent K-class is the tangent class twisted by the canonical line. -/
theorem surface_cotangent_kclass :
    coefficient_class (Tangent.bundle (pure E X e)).data * cocycleKClass (canonicalLine E X) =
      coefficient_class (Tangent.cotangent (pure E X e)).data := by
  let := (pure E X e).charted
  let := (pure E X e).complex 1
  let P := (Tangent.bundle (pure E X e)).data
  let D := (Tangent.cotangent (pure E X e)).data
  let K := (canonicalLine E X).bundleCore.Fiber
  let := modelTopology (H 2) HT
  let := isFiniteRank_model (H 2) HT
  let := unitTopology K
  let := line_finite K
  let := modelTopology (H 2) (Tangent.cotangent (pure E X e)).V
  let := coefficient_finite D
  have h := kZeroClass_eq_of_iso (surfaceDetGlobalIso E X e)
  rw [kZeroClass_tensor] at h
  exact h

end IndexInterop
