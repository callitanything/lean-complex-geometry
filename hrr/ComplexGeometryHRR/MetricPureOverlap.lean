module

public import ComplexGeometryHRR.MetricTangentOverlap

@[expose] public section

/-! The metric comparison agrees on overlaps for actual tangent and
coefficient vectors, before choosing any normal frame. -/
noncomputable section
namespace IndexInterop
open Bundle Matrix ExteriorAlgebra
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates ComplexGeometry.DolParityTransition
open scoped Manifold Matrix

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)] {P : HolBundle.Presentation A V r}
  (b : A.Pure n) (g : Fundamental.Metric b)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem fixedDisplay_metricColumns_overlap (i j x : X)
    (hi : x ∈ (fixedDisplay b P i).base) (hj : x ∈ (fixedDisplay b P j).base) :
    letI := b.charted
    letI := b.complex 1
    ∀ (a : ExteriorAlgebra ℂ (HT x)) (v : V x),
    let di := fixedDisplay b P i
    let dj := fixedDisplay b P j
    let ti := (trivializationAt (H n) HT i).linearEquivAt ℂ x (di.source hi)
    let tj := (trivializationAt (H n) HT j).linearEquivAt ℂ x (dj.source hj)
    metricColumns ((di.baseMetric g).m (di.e x)) (ExteriorAlgebra.map ti.toLinearMap a)
      (P.frameEquiv (P.cover i).choose x hi.2 v) =
    displayColumnPull di dj x
      (metricColumns ((dj.baseMetric g).m (dj.e x)) (ExteriorAlgebra.map tj.toLinearMap a)
        (P.frameEquiv (P.cover j).choose x hj.2 v)) := by
  let := b.charted
  let := b.complex 1
  intro a v
  dsimp only
  let ti := (trivializationAt (H n) HT i).linearEquivAt ℂ x ((fixedDisplay b P i).source hi)
  let tj := (trivializationAt (H n) HT j).linearEquivAt ℂ x ((fixedDisplay b P j).source hj)
  let J := displayJacobian (fixedDisplay b P i) (fixedDisplay b P j) x
  have ht : tj.toLinearMap = J.mulVecLin.comp ti.toLinearMap := by
    apply LinearMap.ext
    intro w
    exact fixedDisplay_tangent_change b i j x hi hj w
  have ha : ExteriorAlgebra.map tj.toLinearMap a = ExteriorAlgebra.map J.mulVecLin
      (ExteriorAlgebra.map ti.toLinearMap a) := by
    rw [ht, ← ExteriorAlgebra.map_comp_map]
    rfl
  rw [ha, fixedDisplay_coefficient_read b i j x hi hj v]
  exact fixedDisplay_metricColumns_pull b g i j x hi hj _ _
