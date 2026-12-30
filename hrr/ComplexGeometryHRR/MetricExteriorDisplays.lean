module

public import ComplexGeometryHRR.MetricExteriorColumns
public import ComplexGeometry.Analysis.Dolbeault.MetricTransition

@[expose] public section

/-! The metric exterior overlap equation in the actual fixed displays. -/
noncomputable section
namespace IndexInterop

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.OneOne ANNS.ChapterIII.Bidegree
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open ComplexGeometry.DolParityTransition ComplexGeometry.DolbeaultRealAtlas ComplexGeometry.DolCoordinates
open HolBundle.Presentation.Hodge.DisplayProbe
open Matrix ExteriorAlgebra
open scoped Matrix

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (b : A.Pure n)

theorem fixedDisplay_metricColumns_pull (g : Fundamental.Metric b) (i j x : X)
    (hi : x ∈ (fixedDisplay b P i).base) (hj : x ∈ (fixedDisplay b P j).base)
    (a : ExteriorAlgebra ℂ (H n)) (c : Fin r → ℂ) :
    let di := fixedDisplay b P i
    let dj := fixedDisplay b P j
    let J := displayJacobian di dj x
    metricColumns ((di.baseMetric g).m (di.e x)) a (displayCoefficientMatrix di dj x *ᵥ c) =
      displayColumnPull di dj x
        (metricColumns ((dj.baseMetric g).m (dj.e x)) (ExteriorAlgebra.map J.mulVecLin a) c) := by
  dsimp only
  rw [fixedDisplay_metric_change b g i j x hi hj]
  exact metricColumns_pull _ _ _ _ _
