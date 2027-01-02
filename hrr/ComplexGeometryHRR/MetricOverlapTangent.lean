module

public import ComplexGeometryHRR.MetricOverlapFrames
public import ComplexGeometry.Analysis.Dolbeault.FixedDisplay

@[expose] public section

/-! The tangent coordinate vectors on two fixed displays are related by
the holomorphic Jacobian in its geometric direction. -/
noncomputable section
namespace IndexInterop
open Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates ComplexGeometry.DolParityTransition
open scoped Manifold Matrix

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)] {P : HolBundle.Presentation A V r} (b : A.Pure n)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem tangent_chart_coordinate (i x : X) (hi : x ∈ (fixedDisplay b P i).base) :
    letI := b.charted
    letI := b.complex 1
    ∀ v : HT x,
      (trivializationAt (H n) HT i).linearEquivAt ℂ x ((fixedDisplay b P i).source hi) v =
        tangentCoordChange 𝓘(ℂ, H n) x i x (tangentSpaceCastModel 𝓘(ℂ, H n) x v) := by
  let := b.charted
  let := b.complex 1
  intro v
  let t := trivializationAt (H n) HT i
  have hx : x ∈ t.baseSet := (fixedDisplay b P i).source hi
  have he : (t.linearEquivAt ℂ x hx) v = (t.linearMapAt ℂ x) v := by
    exact (LinearMap.congr_fun (t.linearMapAt_def_of_mem hx) v).symm
  change (t.linearEquivAt ℂ x hx) v = _
  rw [he]
  change (t.continuousLinearMapAt ℂ x) v = _
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core ((fixedDisplay b P i).source hi)]
  rfl
