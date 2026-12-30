module

public import ComplexGeometryHRR.CotangentVelocity
public import ComplexGeometryHRR.MetricCenterTangent

@[expose] public section

/-! Read and write tangent vectors in the preferred chart at a point. -/
noncomputable section
namespace IndexInterop
open ComplexGeometry ComplexGeometry.ANNSComparison ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexTangent Bundle
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open TopologicalSpace IsManifold
open scoped ContDiff Manifold Matrix Bundle
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The tangent frame based at a point reads the preferred tangent model. -/
theorem preferred_tangent_read (x : X) :
    letI := (pure E X e).charted
    letI := (pure E X e).complex 1
    ∀ v : (Tangent.bundle (pure E X e)).V x, ((Tangent.bundle (pure E X e)).data).read x x v = v := by
  let := (pure E X e).charted
  let := (pure E X e).complex 1
  intro v
  let P := HolBundle.ProductBundle.bundle (coordinateAtlas E X e) 1
  have h := tangent_center_equiv (P := P) (pure E X e) x
  have hv := congrArg (fun L ↦ L v) h
  have hx : x ∈ ((Tangent.bundle (pure E X e)).data).U x := (pure E X e).mem x
  rw [((Tangent.bundle (pure E X e)).data).read_apply hx]
  change ((trivializationAt (H n) (TangentSpace 𝓘(ℂ, H n)) x) ⟨x, v⟩).2 = _
  let t := trivializationAt (H n) (TangentSpace 𝓘(ℂ, H n)) x
  have hm : x ∈ t.baseSet := (fixedDisplay (pure E X e) P x).source (fixedDisplay_mem (pure E X e) P x)
  have h1 : (t.linearMapAt ℂ x) v = (t ⟨x, v⟩).2 :=
    congrFun (t.coe_linearMapAt_of_mem (R := ℂ) hm) v
  have h2 : (t.linearMapAt ℂ x) v = (t.linearEquivAt ℂ x hm) v :=
    LinearMap.congr_fun (t.linearMapAt_def_of_mem hm) v
  exact h1.symm.trans (h2.trans hv)


set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The write map is the derivative from the selected chart to the preferred chart. -/
theorem preferred_tangent_write (p x : X) (hp : x ∈ (chartAt E p).source) (v : H n) :
    letI := (pure E X e).charted
    letI := (pure E X e).complex 1
    ((Tangent.bundle (pure E X e)).data).write p x v = e (tangentCoordChange 𝓘(ℂ, E) p x x (e.symm v)) := by
  let := (pure E X e).charted
  let := (pure E X e).complex 1
  have ha : x ∈ ((pure E X e).coord p).source := hp
  have hb : x ∈ ((pure E X e).coord x).source := (pure E X e).mem x
  have h := Tangent.coordinate (pure E X e) p x ha hb v
  rw [((Tangent.bundle (pure E X e)).data).transition_apply hb ha, preferred_tangent_read] at h
  exact h.trans (transferred_velocity E X e p x x hp (mem_chart_source E x) v)

end IndexInterop
