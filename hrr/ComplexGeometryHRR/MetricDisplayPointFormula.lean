module

public import ComplexGeometryHRR.MetricDisplayPointIso

@[expose] public section

/-! Evaluation of the actual pointwise isomorphism on pure tensors. -/
noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.OneOne ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open ComplexGeometry.DolParityCoordinates ComplexGeometry.DolbeaultSymbol
open scoped Bundle Manifold TensorProduct ComplexOrder
attribute [local instance] holTangentNorm holTangentNormedSpace

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (b : A.Pure n) (g : Fundamental.Metric b)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (δ : ZMod 2)
  (e : F ≃L[ℂ] ComplexGeometry.DolParityCoordinates.Model n r δ.val)

local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem displayPointIso_pure (i x : X) (hx : x ∈ (fixedDisplay b P i).base) :
    letI := b.charted
    letI := b.complex 1
    ∀ (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (HT x)) δ) (v : V x),
    let chart := trivializationAt (H n) HT i
    let chartLin := chart.linearEquivAt ℂ x ((fixedDisplay b P i).source hx)
    let frameLin := P.frameEquiv (P.cover i).choose x hx.2
    let d := (productCore b P 0 (degree δ.val) e).localTriv i
    let dLin := d.linearEquivAt ℂ x hx
    (parityCoordinates (ZMod.val_lt δ) (e (dLin (displayPointIso b g δ e i x hx (a ⊗ₜ[ℂ] v))))).val =
      metricColumns (((fixedDisplay b P i).baseMetric g).m ((fixedDisplay b P i).e x))
        (ExteriorAlgebra.map chartLin.toLinearMap a.val) (frameLin v) := by
  let := b.charted
  let := b.complex 1
  intro a v
  dsimp only [displayPointIso]
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.apply_symm_apply]
  simp only [← ContinuousLinearEquiv.coe_toLinearEquiv]
  erw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact metricPointColumns_pure _ _ _ _ _
