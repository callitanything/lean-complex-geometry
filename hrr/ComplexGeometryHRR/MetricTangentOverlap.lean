module

public import ComplexGeometryHRR.MetricOverlapTangent
public import ComplexGeometry.Analysis.Dolbeault.ColumnTransition

@[expose] public section

/-! The actual holomorphic tangent coordinates transform by the display Jacobian. -/
noncomputable section
namespace IndexInterop
open Bundle Matrix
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
theorem fixedDisplay_tangent_change (i j x : X)
    (hi : x ∈ (fixedDisplay b P i).base) (hj : x ∈ (fixedDisplay b P j).base) :
    letI := b.charted
    letI := b.complex 1
    ∀ v : HT x,
      (trivializationAt (H n) HT j).linearEquivAt ℂ x ((fixedDisplay b P j).source hj) v =
        displayJacobian (fixedDisplay b P i) (fixedDisplay b P j) x *ᵥ
          (trivializationAt (H n) HT i).linearEquivAt ℂ x ((fixedDisplay b P i).source hi) v := by
  let := b.charted
  let := b.complex 1
  intro v
  rw [tangent_chart_coordinate b j x hj, tangent_chart_coordinate b i x hi]
  have hx : x ∈ (extChartAt 𝓘(ℂ, H n) x).source ∩
      (extChartAt 𝓘(ℂ, H n) i).source ∩ (extChartAt 𝓘(ℂ, H n) j).source := by
    simp only [extChartAt_source]
    exact ⟨⟨b.mem x, (fixedDisplay b P i).source hi⟩, (fixedDisplay b P j).source hj⟩
  have hc := tangentCoordChange_comp (I := 𝓘(ℂ, H n)) (w := x) (x := i) (y := j) (z := x)
    (v := tangentSpaceCastModel 𝓘(ℂ, H n) x v) hx
  rw [b.holomorphic_velocity, b.holomorphic_velocity, b.holomorphic_velocity] at hc
  have hJ (u : H n) : displayJacobian (fixedDisplay b P i) (fixedDisplay b P j) x *ᵥ u =
      b.velocity i j x u := by
    change (Jacobian.hol ((b.coord i).symm.trans (b.coord j)) (b.coord i x)).mulVec u = _
    exact b.velocity_matrix i j x u
  rw [hJ, b.holomorphic_velocity, b.holomorphic_velocity]
  exact hc.symm
