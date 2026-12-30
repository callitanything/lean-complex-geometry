module

public import ComplexGeometryHRR.MetricDolbeaultOverlap

@[expose] public section

/-! The pointwise Dolbeault comparison is independent of the display. -/
noncomputable section
namespace IndexInterop
open Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open ComplexGeometry.DolParityCoordinates ComplexGeometry.DolParityTransition
open scoped Bundle Manifold TensorProduct
attribute [local instance] holTangentNorm holTangentNormedSpace

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)] {P : HolBundle.Presentation A V r}
  (b : A.Pure n) (g : Fundamental.Metric b)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (δ : ZMod 2)
  (e : F ≃L[ℂ] ComplexGeometry.DolParityCoordinates.Model n r δ.val)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem displayPointIso_overlap_pure (i j x : X)
    (hi : x ∈ (fixedDisplay b P i).base) (hj : x ∈ (fixedDisplay b P j).base) :
    letI := b.charted
    letI := b.complex 1
    ∀ (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (HT x)) δ) (v : V x),
      displayPointIso b g δ e i x hi (a ⊗ₜ[ℂ] v) =
        displayPointIso b g δ e j x hj (a ⊗ₜ[ℂ] v) := by
  let := b.charted
  let := b.complex 1
  intro a v
  let di := (productCore b P 0 (degree δ.val) e).localTriv i
  let dj := (productCore b P 0 (degree δ.val) e).localTriv j
  let wi := displayPointIso b g δ e i x hi (a ⊗ₜ[ℂ] v)
  let wj := displayPointIso b g δ e j x hj (a ⊗ₜ[ℂ] v)
  apply (di.linearEquivAt ℂ x hi).injective
  apply e.injective
  apply (parityCoordinates (ZMod.val_lt δ)).injective
  apply Subtype.ext
  have ht := displayDolbeault_coordinate_change b δ e i j x hi hj wj
  have hcol := congrArg (fun z ↦ (parityCoordinates (ZMod.val_lt δ) z).val) ht
  rw [parityCoordinates_transition b (ZMod.val_lt δ) i j x hi hj] at hcol
  calc
    _ = metricColumns (((fixedDisplay b P i).baseMetric g).m ((fixedDisplay b P i).e x))
      (ExteriorAlgebra.map ((trivializationAt (H n) HT i).linearEquivAt ℂ x
        ((fixedDisplay b P i).source hi)).toLinearMap a.val)
      (P.frameEquiv (P.cover i).choose x hi.2 v) := displayPointIso_pure b g δ e i x hi a v
    _ = displayColumnPull (fixedDisplay b P i) (fixedDisplay b P j) x
      (metricColumns (((fixedDisplay b P j).baseMetric g).m ((fixedDisplay b P j).e x))
        (ExteriorAlgebra.map ((trivializationAt (H n) HT j).linearEquivAt ℂ x
          ((fixedDisplay b P j).source hj)).toLinearMap a.val)
        (P.frameEquiv (P.cover j).choose x hj.2 v)) :=
      fixedDisplay_metricColumns_overlap b g i j x hi hj a.val v
    _ = _ := by
      rw [← displayPointIso_pure b g δ e j x hj a v]
      exact hcol.symm
