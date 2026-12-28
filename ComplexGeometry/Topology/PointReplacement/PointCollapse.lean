module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Order

/-!
# Collapsing a nonempty subset to a point

Represent each singleton fibre by its unique point. The distinguished
fibre is represented by one fixed member. Use the quotient topology.
-/

@[expose] public noncomputable section

open Function Filter Set Topology TopologicalSpace
open scoped Topology

namespace ComplexGeometry

@[ext] structure PointCollapse {X : Type*} {S : Set X} (a : S) where
  rep : X
  canonical : rep ∈ S → rep = a

namespace PointCollapse

variable {X : Type*} {S : Set X} (a : S)

def centre : PointCollapse a := ⟨a,fun _ ↦ rfl⟩

open scoped Classical in
def project (x : X) : PointCollapse a :=
  if h : x ∈ S then centre a else ⟨x,fun hx ↦ (h hx).elim⟩

@[simp] theorem rep_centre : (centre a).rep = a := rfl

theorem project_of_mem {x : X} (hx : x ∈ S) : project a x = centre a := by
  simp [project,hx]

theorem rep_project {x : X} (hx : x ∉ S) : (project a x).rep = x := by
  simp [project,hx]

@[simp] theorem project_rep (y : PointCollapse a) : project a y.rep = y := by
  by_cases hy : y.rep ∈ S
  · rw [project_of_mem a hy]
    exact PointCollapse.ext (y.canonical hy).symm
  · exact PointCollapse.ext (rep_project a hy)

theorem surjective_project : Surjective (project a) := fun y ↦ ⟨y.rep,project_rep a y⟩

@[simp] theorem project_eq_centre {x : X} : project a x = centre a ↔ x ∈ S := by
  refine ⟨fun h ↦ ?_,project_of_mem a⟩
  by_contra hx
  have he : x = a.val := (rep_project a hx).symm.trans (congrArg rep h)
  exact hx (he.symm ▸ a.property)

@[simp] theorem rep_mem {y : PointCollapse a} : y.rep ∈ S ↔ y = centre a := by
  rw [← project_eq_centre a,project_rep]

theorem project_eq_project {x y : X} :
    project a x = project a y ↔ x = y ∨ x ∈ S ∧ y ∈ S := by
  constructor
  · intro h
    by_cases hx : x ∈ S
    · exact .inr ⟨hx,(project_eq_centre a).mp (h.symm.trans (project_of_mem a hx))⟩
    have hy : y ∉ S := fun hy ↦ hx ((project_eq_centre a).mp (h.trans (project_of_mem a hy)))
    exact .inl ((rep_project a hx).symm.trans ((congrArg rep h).trans (rep_project a hy)))
  · rintro (rfl|⟨hx,hy⟩)
    · rfl
    · rw [project_of_mem a hx,project_of_mem a hy]

theorem fibre_ne_centre {y : PointCollapse a} (hy : y ≠ centre a) :
    project a ⁻¹' {y} = {y.rep} := by
  ext x
  change project a x = y ↔ x = y.rep
  constructor
  · intro h
    have hx : x ∉ S := fun hs ↦ hy (h.symm.trans (project_of_mem a hs))
    exact (rep_project a hx).symm.trans (congrArg rep h)
  · rintro rfl
    exact project_rep a _

theorem fibre_centre : project a ⁻¹' {centre a} = S := by
  ext x
  exact project_eq_centre a

variable [TopologicalSpace X]

instance : TopologicalSpace (PointCollapse a) := coinduced (project a) inferInstance

theorem isQuotientMap : IsQuotientMap (project a) := ⟨⟨rfl⟩,surjective_project a⟩

theorem continuous_project : Continuous (project a) := (isQuotientMap a).continuous

end PointCollapse

end ComplexGeometry
