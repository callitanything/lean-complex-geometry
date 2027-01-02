module

import ComplexGeometry.Surface.Normalization.IrreducibleGenus
import ComplexGeometry.Surface.Divisor.Connected.ConnectedReducedDivisor
import ComplexGeometry.Surface.Divisor.Component.DegreeOneDivisor
import ComplexGeometry.Surface.Divisor.Component.DegreeOneComponent
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection

/-!
# Sections of a degree one restriction to a reduced irreducible curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {d : finrank ℂ E = 2}
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
variable {s : L.sections} (hr : L.IsReducedSection s {x | s.val x = 0})
  (hi : IsIrreducibleAnalyticSubset E {x | s.val x = 0})

include hr hi

theorem IsReducedSection.connected_support_of_irreducible (d : finrank ℂ E = 2) :
    IsConnected {x | s.val x = 0} := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := hr.exists_connected_normalization d hi
  rw [← h.range_eq]
  exact isConnected_range h.holomorphic.continuous

theorem IsReducedSection.finrank_of_irreducible_degree_one
    (hd : H.intersectionNumber d L = 1) :
    finrank ℂ (moduleCohomology (divisorModule s H) 0) ≤ 2 ∧
      (1 < finrank ℂ (moduleCohomology (divisorModule s H) 0) → arithmeticGenus s = 0) := by
  let D := IsCompactDivisor.of_dense hr.dense_nonzero
  have hc := hr.connected_support_of_irreducible hi d
  have hn := D.isNumericallyConnected_of_reduced d hr hc
  obtain ⟨x,hx⟩ := hc.nonempty
  obtain ⟨C,_⟩ := D.exists_component hx
  have he (T : ↥(divisorComponents s)) : T.val = {x | s.val x = 0} :=
    Subset.antisymm T.property.1.2 (T.property.2 ⟨hi,Subset.rfl⟩ T.property.1.2)
  have huniq (T : ↥(divisorComponents s)) : T = C :=
    Subtype.ext ((he T).trans (he C).symm)
  let A := isDivisorLine_divisorModule H s
  have hw : D.weight C = 1 := D.weight_of_reduced C hr
  have hdeg : D.multidegree d A C = 1 := by
    let := D.finite.fintype
    have hh : D.lineDegree d A = 1 := (D.lineDegree_divisorModule d H).trans
      ((D.degree_eq_intersectionNumber d H).trans hd)
    rw [D.lineDegree_eq_sum,Finset.sum_eq_single C,hw,Nat.cast_one,one_mul] at hh
    · exact hh
    · exact fun j _ hne ↦ (hne (huniq j)).elim
    · simp
  have he' : ∀ j, j ≠ C → D.multidegree d A j ≤ 0 :=
    fun j hj ↦ (hj (huniq j)).elim
  by_cases ht : 1 < finrank ℂ (moduleCohomology (divisorModule s H) 0)
  · refine ⟨(IsCompactDivisor.IsNumericallyConnected.finrank_eq_two_of_one_lt D C d A
      hn hw he' hdeg ht).le,fun _ ↦ ?_⟩
    apply (hr.arithmeticGenus_eq_zero_iff_rational d hi).mpr
    rw [← he C]
    exact IsCompactDivisor.IsNumericallyConnected.rational_component_of_one_lt_finrank
      D C d A hn hw he' hdeg ht
  exact ⟨by omega,fun hh ↦ (ht hh).elim⟩

end ComplexGeometry.LineCocycle
