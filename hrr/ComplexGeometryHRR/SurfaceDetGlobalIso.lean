module

public import ComplexGeometryHRR.SurfaceDetLocalAgreement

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

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The tangent bundle twisted by the canonical line is the cotangent bundle. -/
def surfaceDetGlobalIso :
    letI := (pure E X e).charted
    letI := (pure E X e).complex 1
    let K := (canonicalLine E X).bundleCore.Fiber
    letI := modelTopology (H 2) HT
    letI := unitTopology K
    letI := modelTopology (H 2) (Tangent.cotangent (pure E X e)).V
    Iso (fun x ↦ HT x ⊗[ℂ] K x) (Tangent.cotangent (pure E X e)).V := by
  letI := (pure E X e).charted
  letI := (pure E X e).complex 1
  let P := (Tangent.bundle (pure E X e)).data
  let D := (Tangent.cotangent (pure E X e)).data
  let K := (canonicalLine E X).bundleCore.Fiber
  letI := modelTopology (H 2) HT
  letI := isFiniteRank_model (H 2) HT
  letI := unitTopology K
  letI := line_finite K
  letI := modelTopology (H 2) (Tangent.cotangent (pure E X e)).V
  letI := coefficient_finite D
  let U : X → TopologicalSpace.Opens X := P.U
  let q (x : X) : HT x ⊗[ℂ] K x ≃ₗ[ℂ] (Tangent.cotangent (pure E X e)).V x := determinantFiberEquiv
  let l (p : X) : Iso ((Subtype.val : U p → X) *ᵖ (fun x ↦ HT x ⊗[ℂ] K x))
      ((Subtype.val : U p → X) *ᵖ (Tangent.cotangent (pure E X e)).V) := surfaceDetLocalIso E X e p
  have hq (p : X) (x : U p) : (l p).linearEquiv x = q x.val := surfaceDetLocalIso_eq E X e p x
  exact isoOfPullbackCover U (fun x ↦ ⟨x, (pure E X e).mem x⟩) q l hq

end IndexInterop
