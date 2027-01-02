module

import ComplexGeometry.Surface.Intersection.RankOne.PositiveSquare
import ComplexGeometry.Divisor.Reduced.ReducedUnit
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Divisor.Residual.CancelSectionGerm
import ComplexGeometry.LineBundle.Euler.EulerOperations

/-!
# Reduced irreducible divisors of degree one for a line bundle positive on every curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {d : finrank ℂ E = 2}
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)

include hp

theorem nowhere_zero_of_nonpositive_degree
    {s : L.sections} (hs : Dense {x | s.val x ≠ 0})
    (hd : H.intersectionNumber d L ≤ 0) (x : M) : s.val x ≠ 0 := by
  intro hx
  have hneg : (H.power (-1)).intersectionNumber d L < 0 := by
    refine (IsCompactDivisor.of_dense hs).intersection_neg_of_negative_curves ?_ hx
    intro S C hc
    rw [intersectionNumber_power_left,neg_one_mul]
    exact neg_neg_of_pos (hp C hc)
  rw [intersectionNumber_power_left,neg_one_mul] at hneg
  omega

theorem reduced_irreducible_of_degree_one
    {s : L.sections} (hs : Dense {x | s.val x ≠ 0})
    (hd : H.intersectionNumber d L = 1) :
    L.IsReducedSection s {x | s.val x = 0} ∧
      IsIrreducibleAnalyticSubset E {x | s.val x = 0} := by
  have he : ∃ x, s.val x = 0 := by
    by_contra! hn
    have ht : L.IsTrivial := ⟨s,hn⟩
    simp [intersectionNumber,ht.eulerClass_eq_zero] at hd
  obtain ⟨x,hx⟩ := he
  let D := IsCompactDivisor.of_dense hs
  obtain ⟨i,_⟩ := D.exists_component hx
  have hr := (D.component i).isReduced_reducedSection
  obtain ⟨f,hf⟩ := (hr.dividesSection_iff (t := s)).mpr
    fun _ hy ↦ IsCompactDivisor.component_zero i hy
  have ht := (dense_nonzero_factors hf hs).2
  have hn := nowhere_zero_of_nonpositive_degree hp ht (by
    rw [intersectionNumber_homLine_right,hd]
    exact sub_nonpos.mpr (hp (D.component i) i.property.1.1))
  have ha := hr.of_mapSections hf hn
  have hz : {y | s.val y = 0} = i.val := Set.ext ha.eq_zero_iff
  rw [hz]
  exact ⟨ha,i.property.1.1⟩

end ComplexGeometry.LineCocycle
