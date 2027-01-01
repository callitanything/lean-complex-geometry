module

public import ComplexGeometry.Surface.Blowup.PointBlowupCharts

/-!
# The chart family on a point blow-up

Retain the model space of the original surface in every chart.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
section ChartConstruction
variable [T1Space X]

def patch : X ⊕ Bool → OpenPartialHomeomorph (PointBlowup e a) E
  | .inl x => (away e a).trans (chartAt E x)
  | .inr c => (coord e a c).transHomeomorph e.symm.toHomeomorph

open scoped Classical in
def patchIndex (p : PointBlowup e a) : X ⊕ Bool :=
  if p.base = a then .inr (index p.direction) else .inl p.base

omit [T1Space X] in
theorem patchIndex_exceptional (q : RiemannSphere) :
    patchIndex e a (exceptional e a q) = .inr (index q) := by
  unfold patchIndex
  rw [ite_eq_left (show (exceptional e a q).base = a from rfl)]
  rfl

omit [T1Space X] in
theorem patchIndex_away {p : PointBlowup e a} (hp : p.base ≠ a) :
    patchIndex e a p = .inl p.base := ite_eq_right hp

theorem mem_patch (p : PointBlowup e a) : p ∈ (patch e a (patchIndex e a p)).source := by
  by_cases h : p.base = a
  · rw [patchIndex, ite_eq_left h]
    exact ⟨h.symm ▸ mem_centeredChart_source e a, mem_angle p.direction⟩
  · rw [patchIndex_away e a h]
    exact ⟨h,mem_chart_source E p.base⟩

end ChartConstruction

instance : ChartedSpace E (PointBlowup e a) := by
  let : T1Space X := ChartedSpace.t1Space E X
  exact {
    atlas := range (patch e a)
    chartAt p := patch e a (patchIndex e a p)
    mem_chart_source := mem_patch e a
    chart_mem_atlas p := ⟨patchIndex e a p,rfl⟩ }

section ChartProperties
variable [T1Space X]

theorem chartAt_exceptional (q : RiemannSphere) :
    chartAt E (exceptional e a q) = patch e a (.inr (index q)) :=
  congrArg (patch e a) (patchIndex_exceptional e a q)

theorem chartAt_away {p : PointBlowup e a} (hp : p.base ≠ a) :
    chartAt E p = (away e a).trans (chartAt E p.base) :=
  congrArg (patch e a) (patchIndex_away e a hp)

theorem patch_inr_apply (c : Bool) (p : PointBlowup e a) :
    patch e a (.inr c) p = e.symm (coord e a c p) := rfl

theorem patch_inr_symm (c : Bool) (v : E) :
    (patch e a (.inr c)).symm v = (coord e a c).symm (e v) := rfl

theorem patch_inr_target {c : Bool} {v : E} :
    v ∈ (patch e a (.inr c)).target ↔ e v ∈ (coord e a c).target := Iff.rfl

end ChartProperties

end PointBlowup

end ComplexGeometry
