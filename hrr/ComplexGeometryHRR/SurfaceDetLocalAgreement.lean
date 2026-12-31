module

public import ComplexGeometryHRR.SurfaceDetLocalIso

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
 theorem surfaceDetLocalIso_eq (p : X) (x : (Tangent.bundle (pure E X e)).data.U p) :
    let := (pure E X e).charted
    let := (pure E X e).complex 1
    let K := (canonicalLine E X).bundleCore.Fiber
    let := modelTopology (H 2) HT
    let := unitTopology K
    let := modelTopology (H 2) (Tangent.cotangent (pure E X e)).V
    (surfaceDetLocalIso E X e p).linearEquiv x = determinantFiberEquiv := by
  let := (pure E X e).charted
  let := (pure E X e).complex 1
  let P := (Tangent.bundle (pure E X e)).data
  let D := (Tangent.cotangent (pure E X e)).data
  let K := (canonicalLine E X).bundleCore.Fiber
  let := modelTopology (H 2) HT
  let := unitTopology K
  let := modelTopology (H 2) (Tangent.cotangent (pure E X e)).V
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext
  ext v
  change (surfaceDetLocalIso E X e p).linearEquiv x (v ⊗ₜ[ℂ] (1 : ℂ)) = determinantFiberEquiv (v ⊗ₜ[ℂ] (1 : ℂ))
  apply (Function.LeftInverse.injective (D.write_read x.property))
  dsimp only [surfaceDetLocalIso, Iso.trans, Iso.symm, Iso.tensor]
  simp only [LinearEquiv.trans_apply]
  let := modelTopology (H 2) (Bundle.Trivial (D.U p) (H 2))
  have hd (w : (Tangent.cotangent (pure E X e)).V x.val) :
      D.read p x.val w = (presentationFrameIso D p).linearEquiv x w := rfl
  rw [hd]
  erw [LinearEquiv.apply_symm_apply]
  let : ((canonicalLine E X).bundleCore.localTriv p).IsLinear ℂ := inferInstance
  change Dual.pack 2 (LinearMap.toContinuousLinearMap (determinantFiberEquiv
    (P.read p x.val v ⊗ₜ[ℂ] ((canonicalLine E X).bundleCore.localTriv p).linearMapAt ℂ x.val (show K x.val from (1 : ℂ))))) = _
  have hc : ((canonicalLine E X).bundleCore.localTriv p).linearMapAt ℂ x.val
      (show K x.val from (1 : ℂ)) = transition E x.val p x.val := by
    have h := congrFun (((canonicalLine E X).bundleCore.localTriv p).coe_linearMapAt_of_mem
      (R := ℂ) x.property) (show K x.val from (1 : ℂ))
    rw [VectorBundleCore.localTriv_apply] at h
    change _ = transition E x.val p x.val * 1 at h
    simpa only [mul_one] using h
  rw [hc]
  rw [(Dual.coordinates P).read_eq x.property]
  change (Dual.pack 2) _ = (Dual.pack 2) (Dual.express P p x.val (determinantFiberEquiv (v ⊗ₜ[ℂ] (1 : ℂ))))
  apply congrArg (Dual.pack 2)
  ext w
  change determinantFiberEquiv (P.read p x.val v ⊗ₜ[ℂ] transition E x.val p x.val) w =
    Dual.express P p x.val (determinantFiberEquiv (v ⊗ₜ[ℂ] (1 : ℂ))) w
  simpa only [mul_one] using (determinant_read_change E X e p x.val x.property v w 1).symm
end IndexInterop
