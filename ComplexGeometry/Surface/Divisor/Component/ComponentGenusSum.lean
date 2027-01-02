module

public import ComplexGeometry.Surface.Fibration.Intersection.ComponentIntersection
import ComplexGeometry.Surface.Divisor.Tree.ReducedUnionGenus

/-!
# Arithmetic genus in terms of the irreducible components and their pairwise intersections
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

theorem componentWeight_sum_insert (F : Finset ↥(analyticComponents E S)) (ha : A ∉ F) :
    (∑ C ∈ insert A F, ∑ D ∈ insert A F, h.componentWeight d C D) =
      2 * (∑ C ∈ F, h.componentWeight d C A) +
      ∑ C ∈ F, ∑ D ∈ F, h.componentWeight d C D := by
  simp only [Finset.sum_insert ha,componentWeight_self,zero_add,Finset.sum_add_distrib]
  rw [Finset.sum_congr (s₁ := F) (s₂ := F) rfl (fun C _ ↦ h.componentWeight_comm d A C)]
  ring

theorem twice_arithmeticGenus_componentsUnion (F : Finset ↥(analyticComponents E S)) :
    2 * (h.componentsUnion d F).arithmeticGenus =
      2 + (∑ C ∈ F, (2 * h.componentGenus C - 2)) +
        ∑ C ∈ F, ∑ D ∈ F, h.componentWeight d C D := by
  induction F using Finset.induction_on with
  | empty =>
    rw [arithmeticGenus_congr _ (empty E X) (by simp),arithmeticGenus_empty d]
    simp
  | @insert A F ha ih =>
    have hf := h.finite_inter_iUnion d A F ha
    have hu := (h.component A.property).union_of_finite d (h.componentsUnion d F) hf
    rw [arithmeticGenus_congr _ hu (Finset.set_biUnion_insert _ _ _),
      arithmeticGenus_union d (h.component A.property) (h.componentsUnion d F) hu hf,
      intersectionNumber_comm,h.intersectionNumber_componentsUnion d A F ha,
      h.componentWeight_sum_insert d A F ha,Finset.sum_insert ha]
    unfold componentGenus at *
    omega

theorem twice_arithmeticGenus [Fintype ↥(analyticComponents E S)] :
    2 * h.arithmeticGenus = 2 + (∑ C, (2 * h.componentGenus C - 2)) +
      ∑ C, ∑ D, h.componentWeight d C D := by
  have he := h.twice_arithmeticGenus_componentsUnion d Finset.univ
  rwa [arithmeticGenus_congr _ h (by simpa using h.iUnion_components)] at he

end IsAnalyticHypersurface

end ComplexGeometry
