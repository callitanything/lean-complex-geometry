module

public import ComplexGeometryHRR.MetricSelfCoordinates
public import ComplexGeometry.Analysis.Dolbeault.FixedDisplay

@[expose] public section

/-! The tangent trivialization centered at a point is its canonical model. -/
noncomputable section
namespace IndexInterop
open Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open scoped Manifold

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)] {P : HolBundle.Presentation A V r} (b : A.Pure n)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem tangent_center_equiv (x : X) :
    letI := b.charted
    letI := b.complex 1
    (trivializationAt (H n) HT x).linearEquivAt ℂ x ((fixedDisplay b P x).source (fixedDisplay_mem b P x)) =
      (tangentSpaceCastModel 𝓘(ℂ, H n) x).toLinearEquiv := by
  let := b.charted
  let := b.complex 1
  apply LinearEquiv.ext
  intro v
  rw [tangent_chart_coordinate b x x (fixedDisplay_mem b P x)]
  exact tangentCoordChange_self (mem_extChartAt_source x)
