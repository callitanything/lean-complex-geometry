module

public import ComplexGeometryHRR.MetricLocalIsoRead

@[expose] public section

/-! Evaluation of the continuous local bundle comparison on pure tensors. -/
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
  exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace exteriorTopology
  exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback tensorTopology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (b : A.Pure n) (g : Fundamental.Metric b)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (δ : ZMod 2) (e : F ≃L[ℂ] ComplexGeometry.DolParityCoordinates.Model n r δ.val)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem displayBundleIso_pure (i : X) :
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := modelTopology (H r) V
    let D := (productCore b P 0 (degree δ.val) e).Fiber
    letI := modelTopology F D
    let U := (fixedDisplay b P i).base
    ∀ (x : U) (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (HT x.val)) δ) (v : V x.val),
    let chart := trivializationAt (H n) HT i
    let chartLin := chart.linearEquivAt ℂ x.val ((fixedDisplay b P i).source x.property)
    let frameLin := P.frameEquiv (P.cover i).choose x.val x.property.2
    let d := (productCore b P 0 (degree δ.val) e).localTriv i
    let dLin := d.linearEquivAt ℂ x.val x.property
    (parityCoordinates (ZMod.val_lt δ)
      (e (dLin ((displayBundleIso (P := P) b δ e g i).linearEquiv x (a ⊗ₜ[ℂ] v))))).val =
      metricColumns (((fixedDisplay b P i).baseMetric g).m ((fixedDisplay b P i).e x.val))
        (ExteriorAlgebra.map chartLin.toLinearMap a.val) (frameLin v) := by
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := modelTopology (H r) V
  let D := (productCore b P 0 (degree δ.val) e).Fiber
  let := modelTopology F D
  let U := (fixedDisplay b P i).base
  let := modelTopology (H n) (Bundle.Trivial U (H n))
  let Q := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (H n)) δ
  let := modelTopology Q (Bundle.Trivial U Q)
  let := modelTopology (H r) (Bundle.Trivial U (H r))
  let := modelTopology F (Bundle.Trivial U F)
  dsimp only
  intro x a v
  have hdol (w : (productCore b P 0 (degree δ.val) e).Fiber x.val) :
      (displayDolbeaultIso (P := P) b δ e i).linearEquiv x w =
        (((productCore b P 0 (degree δ.val) e).localTriv i).linearEquivAt ℂ x.val x.property) w := by
    let d := (productCore b P 0 (degree δ.val) e).localTriv i
    have hx : x.val ∈ d.baseSet := x.property
    change (d.linearMapAt ℂ x.val) w = (d.linearEquivAt ℂ x.val hx) w
    rw [d.linearMapAt_def_of_mem hx]
    rfl
  have hcancel (w : F) :
      (((productCore b P 0 (degree δ.val) e).localTriv i).linearEquivAt ℂ x.val x.property)
        (((displayDolbeaultIso (P := P) b δ e i).linearEquiv x).symm w) = w := by
    rw [← hdol]
    exact ((displayDolbeaultIso (P := P) b δ e i).linearEquiv x).apply_symm_apply w
  dsimp only [displayBundleIso, Iso.trans, Iso.symm, Iso.tensor]
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, hcancel]
  change (parityCoordinates (ZMod.val_lt δ) (e (constantDisplayLinear δ e
    (((Classical.choose (display_metric_exterior_family (P := P) b g i δ)).linearEquiv x).symm a ⊗ₜ[ℂ]
      (displayCoefficientIso (P := P) b i).linearEquiv x v)))).val = _
  dsimp only [constantDisplayLinear]
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.comm_tmul,
    coefficientColumns_pure]
  simp only [← ContinuousLinearEquiv.coe_toLinearEquiv]
  erw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  funext j
  rw [exteriorColumns_apply]
  change antiExterior n (((displayCoefficientIso (P := P) b i).linearEquiv x v) j •
      ExteriorAlgebra.map (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm.toLinearMap
        (((Classical.choose (display_metric_exterior_family (P := P) b g i δ)).linearEquiv x).symm a).val) =
    (P.frameEquiv (P.cover i).choose x.val x.property.2 v) j •
      metricExterior (((fixedDisplay b P i).baseMetric g).m ((fixedDisplay b P i).e x.val))
        (ExteriorAlgebra.map ((trivializationAt (H n) HT i).linearEquivAt ℂ x.val
          ((fixedDisplay b P i).source x.property)).toLinearMap a.val)
  rw [map_smul, coefficientIso_apply (P := P) b i x v]
  have hinv := display_exterior_family_inverse (P := P) b g i δ x a
  rw [hinv]
  have ht : ((displayTangentMetricIso (P := P) b g i).linearEquiv x).toLinearMap =
      (metricDual (((fixedDisplay b P i).baseMetric g).m ((fixedDisplay b P i).e x.val))).comp
        ((trivializationAt (H n) HT i).linearEquivAt ℂ x.val
          ((fixedDisplay b P i).source x.property)).toLinearMap := by
    apply LinearMap.ext
    intro w
    exact tangentMetricIso_apply (P := P) b g i x w
  rw [ht, metricExterior_factor_comp]
