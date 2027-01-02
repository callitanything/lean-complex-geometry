module

import ComplexGeometry.Analysis.Dolbeault.RealCovectorTransition
public import ComplexGeometry.Analysis.Dolbeault.MetricTransition

/-! # Coordinate changes of the actual real-covector Dolbeault symbol -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Matrix Complex ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.OneOne
open ComplexGeometry.DolCoordinates ComplexGeometry.DolParityCoordinates
open scoped Classical ComplexConjugate Matrix ComplexOrder

namespace ComplexGeometry.DolParityTransition

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (b : A.Pure n)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The same real covector, read in two actual displays, gives compatible
Dolbeault symbols after simultaneously changing coefficient and exterior frames. -/
theorem fixedDisplay_realCovectorSymbol_change (g : Fundamental.Metric b) (i j x : X)
    (hi : x ∈ (fixedDisplay b P i).base) (hj : x ∈ (fixedDisplay b P j).base)
    (ξ : H n →L[ℝ] ℝ) (v : Fin r → Alg n) :
    let a := fixedDisplay b P i
    let d := fixedDisplay b P j
    displayColumnPull a d x (fun k ↦ metricSymbol ((d.baseMetric g).m (d.e x))
      (dualSide .hol 1 ξ (d.e x)) (dualSide .anti 1 ξ (d.e x)) (v k)) =
      fun k ↦ metricSymbol ((a.baseMetric g).m (a.e x))
        (dualSide .hol 1 (ξ ∘ a.coords d) (a.e x))
        (dualSide .anti 1 (ξ ∘ a.coords d) (a.e x)) (displayColumnPull a d x v k) := by
  let a := fixedDisplay b P i
  let d := fixedDisplay b P j
  have hz : a.e x ∈ (Atlas.Pure.between a.e d.e).source :=
    Atlas.Pure.at_point (a.source hi) (d.source hj)
  have hF : DifferentiableAt ℂ (a.coords d) (a.e x) := by
    exact ((Atlas.Pure.transition a.admitted d.admitted).forward _ hz).differentiableAt
  have hpos := (d.baseMetric g).pos (d.e x) (d.to_domain hj)
  have hu := fixedDisplayJacobian_isUnit b i j x hi hj
  have hdet : (Jacobian.hol (a.coords d) (a.e x)).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hp : a.coords d (a.e x) = d.e x := by
    simp only [Display.coords, Function.comp_apply, a.e.left_inv (a.source hi)]
  have h := realCovector_columnPull_linear (displayCoefficientMatrix a d x)
    ((d.baseMetric g).m (d.e x)) ξ (a.coords d) (a.e x) hpos hdet hF v
  dsimp only at h ⊢
  rw [hp] at h
  rw [fixedDisplay_metric_change b g i j x hi hj]
  exact h

end ComplexGeometry.DolParityTransition
