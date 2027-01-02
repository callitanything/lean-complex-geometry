module

public import ComplexGeometry.Surface.Divisor.Component.CurveComponents
public import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
import ComplexGeometry.Surface.Divisor.Tree.ReducedUnionGenus

/-!
# Off-diagonal entries of the intersection matrix
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S : Set X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] (d : finrank ℂ E = 2)

namespace IsAnalyticHypersurface

variable (h : IsAnalyticHypersurface E S) (A B : ↥(analyticComponents E S))

open scoped Classical

/-- Intersection number between distinct components, with the diagonal set to zero. -/
def componentWeight : ℤ :=
  if A = B then 0 else (h.component A.property).intersectionNumber d (h.component B.property)

theorem componentWeight_self : h.componentWeight d A A = 0 := by simp [componentWeight]

theorem componentWeight_of_ne (hne : A ≠ B) :
    h.componentWeight d A B =
      (h.component A.property).intersectionNumber d (h.component B.property) := by simp [componentWeight,hne]

theorem componentWeight_comm : h.componentWeight d A B = h.componentWeight d B A := by
  by_cases he : A = B
  · subst B; rfl
  rw [h.componentWeight_of_ne d A B he,h.componentWeight_of_ne d B A (Ne.symm he),
    intersectionNumber_comm]

theorem componentWeight_nonneg : 0 ≤ h.componentWeight d A B := by
  by_cases he : A = B
  · subst B; rw [componentWeight_self]
  rw [h.componentWeight_of_ne d A B he]
  exact intersectionNumber_nonneg _ _ _ (h.finite_inter_components d A B he)

theorem componentWeight_pos_iff :
    0 < h.componentWeight d A B ↔ A ≠ B ∧ (A.val ∩ B.val).Nonempty := by
  by_cases he : A = B
  · subst B; simp [componentWeight_self]
  rw [h.componentWeight_of_ne d A B he,
    intersectionNumber_pos_iff _ _ _ (h.finite_inter_components d A B he),and_iff_right he]

theorem intersectionNumber_componentsUnion (F : Finset ↥(analyticComponents E S))
    (ha : A ∉ F) :
    (h.componentsUnion d F).intersectionNumber d (h.component A.property) =
      ∑ C ∈ F, h.componentWeight d C A := by
  induction F using Finset.induction_on with
  | empty =>
    rw [intersectionNumber_congr_left d _ (empty E X) _ (by simp),intersectionNumber_empty,
      Finset.sum_empty]
  | @insert C F hc ih =>
    have hne : A ≠ C := fun e ↦ ha (Finset.mem_insert.mpr (.inl e))
    have hf : A ∉ F := fun h ↦ ha (Finset.mem_insert_of_mem h)
    have hu := (h.component C.property).union_of_finite d (h.componentsUnion d F)
      (h.finite_inter_iUnion d C F hc)
    rw [intersectionNumber_congr_left d _ hu _ (Finset.set_biUnion_insert _ _ _),
      intersectionNumber_union d (h.component C.property) (h.componentsUnion d F) _ _ (h.finite_inter_iUnion d C F hc),
      ih hf,Finset.sum_insert hc,h.componentWeight_of_ne d C A hne.symm]

end IsAnalyticHypersurface

end ComplexGeometry
