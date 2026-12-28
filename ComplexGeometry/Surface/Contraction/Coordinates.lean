module

public import ComplexGeometry.Surface.Contraction.CurveContraction

/-!
# Coordinates at the image of the exceptional curve

Both maps descend through proper projections. Their formulas are independent
of the choice of a representative, even above the centre.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

namespace Contraction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {i : RiemannSphere → X}
  {e : E ≃L[ℂ] ℂ × ℂ}
variable (D : Contraction e i)

def coordinate (y : D.Space) : E := (D.localMap.symm (D.rep y)).base

def param (v : E) : D.Space := D.project (D.localMap (lift e (0 : E) v))

theorem target (x : RiemannSphere) : i x ∈ D.localMap.target := by
  rw [← D.agrees]
  exact D.localMap.map_source (D.source x)

theorem symm_curve (x : RiemannSphere) : D.localMap.symm (i x) = exceptional e (0 : E) x := by
  rw [← D.agrees]
  exact D.localMap.left_inv (D.source x)

@[simp] theorem coordinate_centre : D.coordinate D.centre = 0 := by
  change (D.localMap.symm (i infinity)).base = 0
  rw [D.symm_curve]
  rfl

theorem coordinate_project (x : X) :
    D.coordinate (D.project x) = (D.localMap.symm x).base := by
  by_cases hx : x ∈ range i
  · obtain ⟨z,rfl⟩ := hx
    rw [D.project_curve,D.coordinate_centre,D.symm_curve]
    rfl
  · rw [coordinate,D.rep_project hx]

theorem rep_project_mem (x : X) :
    D.rep (D.project x) ∈ D.localMap.target ↔ x ∈ D.localMap.target := by
  by_cases hx : x ∈ range i
  · obtain ⟨z,rfl⟩ := hx
    rw [D.project_curve]
    exact iff_of_true (D.target infinity) (D.target z)
  · rw [D.rep_project hx]

theorem project_localMap_zero {p : PointBlowup e (0 : E)} (hp : p.base = 0) :
    D.project (D.localMap p) = D.centre := by
  obtain ⟨z,rfl⟩ : p ∈ range (exceptional e (0 : E)) := by
    rw [range_exceptional]
    exact hp
  rw [D.agrees,D.project_curve]

theorem source_zero {p : PointBlowup e (0 : E)} (hp : p.base = 0) :
    p ∈ D.localMap.source := by
  rw [← PointReplacement.exceptional_direction hp]
  exact D.source _

@[simp] theorem param_zero : D.param 0 = D.centre := D.project_localMap_zero rfl

theorem param_base (p : PointBlowup e (0 : E)) : D.param p.base = D.project (D.localMap p) := by
  by_cases hp : p.base = 0
  · rw [hp,D.param_zero,D.project_localMap_zero hp]
  · unfold param lift
    rw [PointReplacement.lift_base hp]

theorem lift_base_mem (p : PointBlowup e (0 : E)) :
    lift e (0 : E) p.base ∈ D.localMap.source ↔ p ∈ D.localMap.source := by
  by_cases hp : p.base = 0
  · exact iff_of_true (D.source_zero hp) (D.source_zero hp)
  · unfold lift
    rw [PointReplacement.lift_base hp]

end Contraction

end ComplexGeometry
