module

public import ComplexGeometryHRR.MetricPointColumns
public import ComplexGeometryHRR.MetricExteriorFamily

@[expose] public section

/-! The pointwise comparison uses the actual tangent, coefficient and
Dolbeault fibers in one fixed display. -/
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

def displayPointIso (i x : X) (hx : x ∈ (fixedDisplay b P i).base) :
    letI := b.charted
    letI := b.complex 1
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (HT x)) δ ⊗[ℂ] V x) ≃ₗ[ℂ] (productCore b P 0 (degree δ.val) e).Fiber x := by
  letI := b.charted
  letI := b.complex 1
  let a := fixedDisplay b P i
  let t := trivializationAt (H n) HT i
  have ht : x ∈ t.baseSet := a.source hx
  let tLin := t.linearEquivAt ℂ x ht
  have hf : x ∈ P.U (P.cover i).choose := hx.2
  let vLin := P.frameEquiv (P.cover i).choose x hf
  let hG := (a.baseMetric g).pos (a.e x) (a.to_domain hx)
  let d := (productCore b P 0 (degree δ.val) e).localTriv i
  have hd : x ∈ d.baseSet := hx
  exact (TensorProduct.congr (exteriorParityLinearEquiv tLin δ) vLin).trans
    ((metricPointColumns (r := r) ((a.baseMetric g).m (a.e x)) hG δ).trans
      ((parityCoordinates (ZMod.val_lt δ)).symm.trans
        (e.toLinearEquiv.symm.trans (d.linearEquivAt ℂ x hd).symm)))
