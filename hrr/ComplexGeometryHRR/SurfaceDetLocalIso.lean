module

public import ComplexGeometryHRR.CocycleFrameIso
public import ComplexGeometryHRR.ConstantTensorIso
public import ComplexGeometryHRR.BundleLocalIso
public import AtiyahSinger.Topology.SupportTensorAction
public import ANNS.ChapterII.FlatChernNatural
public import ANNS.ChapterIII.TangentBundleObject
public import ComplexGeometry.Curve.Chern.PointChernEvaluation
public import ComplexGeometry.Curve.Euler.CurveSectionIndex
public import ComplexGeometry.Fibration.Canonical.Restriction.PuncturedChern
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Cohomology.SerreDuality
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import ComplexGeometry.Topology.Betti.BettiDuality
public import ComplexGeometry.Topology.Duality.FourManifold.IntegralDuality
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive

@[expose] public section

/-! Local determinant pairing in the tangent, canonical-line and dual frames. -/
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
/-- The determinant contraction in one chart. -/
def surfaceDetLocalIso (p : X) :
    letI := (pure E X e).charted
    letI := (pure E X e).complex 1
    let P := (Tangent.bundle (pure E X e)).data
    let K := (canonicalLine E X).bundleCore.Fiber
    letI := modelTopology (H 2) HT
    letI := unitTopology K
    letI := modelTopology (H 2) (Tangent.cotangent (pure E X e)).V
    let U := P.U p
    Iso ((Subtype.val : U → X) *ᵖ (fun x ↦ HT x ⊗[ℂ] K x))
      ((Subtype.val : U → X) *ᵖ (Tangent.cotangent (pure E X e)).V) := by
  letI := (pure E X e).charted
  letI := (pure E X e).complex 1
  let P := (Tangent.bundle (pure E X e)).data
  let D := (Tangent.cotangent (pure E X e)).data
  let K := (canonicalLine E X).bundleCore.Fiber
  letI := modelTopology (H 2) HT
  letI : TopologicalSpace (TotalSpace Unit (Tangent.bundle (pure E X e)).V) := modelTopology (H 2) (Tangent.bundle (pure E X e)).V
  letI := coefficient_finite P
  letI := isFiniteRank_model (H 2) HT
  letI := unitTopology K
  letI := line_finite K
  letI := modelTopology (H 2) (Tangent.cotangent (pure E X e)).V
  letI := coefficient_finite D
  let U := P.U p
  letI := modelTopology (H 2) (Bundle.Trivial U (H 2))
  letI := modelTopology ℂ (Bundle.Trivial U ℂ)
  letI := isFiniteRank_model (H 2) (Bundle.Trivial U (H 2))
  letI := isFiniteRank_model ℂ (Bundle.Trivial U ℂ)
  let L : H 2 ⊗[ℂ] ℂ ≃ₗ[ℂ] H 2 := determinantFiberEquiv.trans
    (LinearMap.toContinuousLinearMap.trans (Dual.pack 2).toLinearEquiv)
  have hU : P.U p = (canonicalLine E X).domain p := rfl
  let c : Iso ((Subtype.val : U → X) *ᵖ K) (Bundle.Trivial U ℂ) := by
    letI := modelTopology ℂ (Bundle.Trivial ((canonicalLine E X).domain p) ℂ)
    exact cocycleFrameIso (canonicalLine E X) p
  let d : Iso ((Subtype.val : U → X) *ᵖ (Tangent.cotangent (pure E X e)).V) (Bundle.Trivial U (H 2)) := by
    letI := modelTopology (H 2) (Bundle.Trivial (D.U p) (H 2))
    exact presentationFrameIso D p
  exact (pullbackTensorIso (E := HT) (F := K) (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))).trans
    (((presentationFrameIso P p).tensor c).trans
      ((constantTensorIso (Y := U) L).trans d.symm))

end IndexInterop
