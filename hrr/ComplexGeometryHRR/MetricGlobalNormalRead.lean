module

public import ComplexGeometryHRR.MetricCenterTangent

@[expose] public section

/-! Read the global comparison in a pointwise normal frame. -/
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
  exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback tensorTopology isFiniteRank_tensor
  coreFiberNorm coreFiberNormedSpace

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)] {P : HolBundle.Presentation A V r}
  (b : A.Pure n) (g : Fundamental.Metric b)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (δ : ZMod 2)
  (e : F ≃L[ℂ] ComplexGeometry.DolParityCoordinates.Model n r δ.val)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem metricGlobalIso_normal_pure (x : X) (B : Mat n) (hB : pull (g.val x) B = 1) :
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := modelTopology (H r) V
    let D := (productCore b P 0 (degree δ.val) e).Fiber
    letI := modelTopology F D
    ∀ (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (HT x)) δ) (v : V x),
      normalParityCoordinates (ZMod.val_lt δ) (g.val x) B hB
        (e ((metricGlobalIso (P := P) b g δ e).linearEquiv x (a ⊗ₜ[ℂ] v))) =
      exteriorColumns n r δ (fun j ↦ (P.frameEquiv (P.cover x).choose x (fixedDisplay_mem b P x).2 v) j •
        normalExterior B δ (exteriorParityLinearEquiv
          ((trivializationAt (H n) HT x).linearEquivAt ℂ x ((fixedDisplay b P x).source (fixedDisplay_mem b P x))) δ a)) := by
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := modelTopology (H r) V
  let D := (productCore b P 0 (degree δ.val) e).Fiber
  let := modelTopology F D
  dsimp only
  intro a v
  let ti := (trivializationAt (H n) HT x).linearEquivAt ℂ x ((fixedDisplay b P x).source (fixedDisplay_mem b P x))
  let ai := exteriorParityLinearEquiv ti δ a
  let c := P.frameEquiv (P.cover x).choose x (fixedDisplay_mem b P x).2 v
  have hp : parityCoordinates (ZMod.val_lt δ)
      (e ((metricGlobalIso (P := P) b g δ e).linearEquiv x (a ⊗ₜ[ℂ] v))) =
      metricPointColumns (g.val x) (g.property.1 x) δ (ai ⊗ₜ[ℂ] c) := by
    apply Subtype.ext
    rw [metricPointColumns_pure]
    have h := displayPointIso_pure b g δ e x x (fixedDisplay_mem b P x) a v
    dsimp only at h
    erw [localTriv_center (P := P) b δ e x] at h
    rw [display_metric_center b g P x] at h
    exact h
  change parityBack B (isUnit_of_pull_one hB) (parityCoordinates (ZMod.val_lt δ)
    (e ((metricGlobalIso (P := P) b g δ e).linearEquiv x (a ⊗ₜ[ℂ] v)))) = _
  rw [hp]
  exact metricPointColumns_normal (g.val x) B (g.property.1 x) hB δ ai c
