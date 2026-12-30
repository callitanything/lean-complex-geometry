module

public import ComplexGeometryHRR.MetricGlobalNormalRead
public import ComplexGeometryHRR.FlatBoundary

@[expose] public section

/-! The global comparison read in the normal coordinates used by the boundary. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.OneOne ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open ComplexGeometry.DolParityCoordinates ComplexGeometry.DolbeaultSymbol ComplexGeometry.FrechetOperator
open scoped Bundle Manifold TensorProduct ComplexOrder
attribute [local instance] holTangentNorm holTangentNormedSpace
  exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace exteriorTopology
  exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback tensorTopology isFiniteRank_tensor
  coreFiberNorm coreFiberNormedSpace coreNorm coreNormedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)] (b : A.Pure n) (P : HolBundle.Presentation A V r)
  (g : Fundamental.Metric b) {ke ko : ℕ}
  (ee : EuclideanSpace ℂ (Fin ke) ≃L[ℂ] ComplexGeometry.DolParityCoordinates.Model n r 0)
  (eo : EuclideanSpace ℂ (Fin ko) ≃L[ℂ] ComplexGeometry.DolParityCoordinates.Model n r 1)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

omit [T2Space X] [CompactSpace X] in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem global_even_normal_read (x : X) (B : Mat n) (hB : pull (g.val x) B = 1) :
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := modelTopology (H r) V
    letI := modelTopology (EuclideanSpace ℂ (Fin ke))
      (productCore b P 0 (degree (0 : ZMod 2).val) ee).Fiber
    ∀ (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (HT x)) 0) (v : V x),
      (coefficientColumns n r 0).symm
        (evenCoordinates b P ee x (g.val x) B hB
          ((metricGlobalIso b g 0 ee).linearEquiv x (a ⊗ₜ[ℂ] v))) =
        (P.frameEquiv (P.cover x).choose x (fixedDisplay_mem b P x).2 v) ⊗ₜ[ℂ]
          normalExterior B 0 (exteriorParityLinearEquiv
            ((trivializationAt (H n) HT x).linearEquivAt ℂ x ((fixedDisplay b P x).source (fixedDisplay_mem b P x))) 0 a) := by
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := modelTopology (H r) V
  let := modelTopology (EuclideanSpace ℂ (Fin ke))
    (productCore b P 0 (degree (0 : ZMod 2).val) ee).Fiber
  intro a v
  change (coefficientColumns n r 0).symm ((exteriorColumns n r 0).symm
    (normalParityCoordinates (by decide : 0 < 2) (g.val x) B hB
      (ee ((metricGlobalIso b g 0 ee).linearEquiv x (a ⊗ₜ[ℂ] v))))) = _
  erw [metricGlobalIso_normal_pure (P := P) b g 0 ee x B hB a v, LinearEquiv.symm_apply_apply]
  exact (coefficientColumns n r 0).symm_apply_eq.mpr (coefficientColumns_pure 0 _ _).symm
