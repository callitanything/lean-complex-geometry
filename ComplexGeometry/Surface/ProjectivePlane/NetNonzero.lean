module

import ComplexGeometry.Surface.ProjectivePlane.NetEquations
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection

/-!
# Nontriviality of the equations of a generated net of nonzero square
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {d : finrank ℂ E = 2} {ι : Type*} {H : LineCocycle E X ι}
  (b : Fin 3 → H.sections) (h : ∀ x, (fun j ↦ (b j).val x) ≠ 0)

theorem commonZeros_nonempty_of_ne_zero {κ : Type*} {K : LineCocycle E X κ}
    (hn : H.intersectionNumber d K ≠ 0) (s : H.sections) (t : K.sections) :
    (commonZeros s t).Nonempty := by
  by_cases hs : s = 0
  · by_cases ht : t = 0
    · obtain ⟨x⟩ := (inferInstance : Nonempty X)
      subst s t
      exact ⟨x,rfl,rfl⟩
    by_contra h0
    have he : commonZeros t s = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun x hx ↦ h0 ⟨x,hx.2,hx.1⟩)
    refine hn ((intersectionNumber_comm d H K).trans ?_)
    exact (intersectionNumber_eq_zero_iff d (K.dense_nonzero ht) (he ▸ finite_empty)).mpr he
  by_contra h0
  have he := not_nonempty_iff_eq_empty.mp h0
  exact hn ((intersectionNumber_eq_zero_iff d (H.dense_nonzero hs) (he ▸ finite_empty)).mpr he)

include h in
theorem net_equation_ne_zero (hu : H.intersectionNumber d H ≠ 0) (i : Fin 3) (a : ℂ) :
    b (i.succAbove 0) - a • b i ≠ 0 := by
  intro he
  obtain ⟨x,hi,hk⟩ := commonZeros_nonempty_of_ne_zero hu (b i) (b (i.succAbove 1))
  have hj : (b (i.succAbove 0)).val x = 0 := by
    rw [sub_eq_zero.mp he]
    exact (congrArg (a * ·) hi).trans (mul_zero _)
  exact net_pivot_ne_zero b h i hj hk hi

end ComplexGeometry.LineCocycle
