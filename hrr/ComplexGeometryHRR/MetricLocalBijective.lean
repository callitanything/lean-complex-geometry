module

public import ComplexGeometryHRR.MetricLocalContinuity
public import ANNS.ChapterIII.FrameBaseMetric

@[expose] public section

/-! Positivity makes each local metric dual bijective, including rank zero. -/
noncomputable section
namespace IndexInterop

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.OneOne ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe
open scoped ComplexOrder

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} {b : A.Pure n} (g : Fundamental.Metric b)

theorem display_metricDual_bijective (a : P.Display) (x : a.base) :
    Function.Bijective (metricDual ((a.baseMetric g).m (a.e x.val))) := by
  have hp := (a.baseMetric g).pos (a.e x.val) (a.to_domain x.property)
  have hi : Function.Injective (metricDual ((a.baseMetric g).m (a.e x.val))) := by
    exact Matrix.vecMul_injective_of_isUnit hp.isUnit
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
