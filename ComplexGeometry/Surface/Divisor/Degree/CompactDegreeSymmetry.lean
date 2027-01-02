module

import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorDegree
import ComplexGeometry.AnalyticSet.Component.ContainedComponents
import ComplexGeometry.Divisor.Reduced.ReducedUnion
import ComplexGeometry.Surface.Divisor.Component.ComponentSum
import ComplexGeometry.Surface.Divisor.Degree.CompactProperIntersection
import ComplexGeometry.Surface.Normalization.Euler

/-!
# Symmetry of the intersection of compact divisors on any complex surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))
  [T2Space X] (d : finrank ℂ E = 2)

theorem degree_comm_of_finite (B : IsCompactDivisor a) (hf : (commonZeros s a).Finite) :
    D.degree d K = B.degree d L := by
  have hf' : (commonZeros a s).Finite := hf.subset fun _ hx ↦ ⟨hx.2,hx.1⟩
  rw [D.degree_eq_sum_localIntersection d hf,B.degree_eq_sum_localIntersection d hf']
  simp_rw [localIntersection_comm s a]

theorem degree_comm_of_reduced (B : IsCompactDivisor a) (hr : L.IsReducedSection s S)
    (ht : K.IsReducedSection a T) (hi : IsIrreducibleAnalyticSubset E S)
    (hj : IsIrreducibleAnalyticSubset E T) :
    D.degree d K = B.degree d L := by
  by_cases h : T ⊆ {x | s.val x = 0}
  · have he : {x | s.val x = 0} = S := Set.ext hr.eq_zero_iff
    subst S
    have hT := D.hypersurface.mem_components_of_irreducible ht.isAnalyticHypersurface hj h
    have hz := Subset.antisymm h (hT.2 ⟨hi,Subset.rfl⟩ h)
    subst T
    obtain ⟨Y⟩ := D.hypersurface.nonempty_compactNormalization d D.compact hi
    obtain ⟨g,_⟩ := hr.exists_iso ht
    rw [D.degree_of_reduced d hr hi Y,B.degree_of_reduced d ht hj Y]
    exact (g.pullback Y.holomorphic).degree_eq.symm
  exact D.degree_comm_of_finite d B (D.finite_commonZeros_of_irreducible d ht hj h)

theorem degree_eq_weighted_components (B : IsCompactDivisor a) :
    B.degree d L = ∑ᶠ j : ↥(divisorComponents s),
      (D.weight j : ℤ) * B.degree d (D.component j).reducedLine := by
  symm
  exact D.sum_weight_mul (fun J ↦ B.degree d J)
    (fun j ↦ B.degree d (D.component j).reducedLine)
    (fun _ h ↦ B.degree_eq_zero_of_trivial d h) (fun _ _ ↦ B.degree_homLine d _ _)

theorem degree_comm (B : IsCompactDivisor a) : D.degree d K = B.degree d L := by
  let := D.finite.fintype
  let := B.finite.fintype
  rw [B.degree_eq_weighted_components d D,B.degree_eq_sum,finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [← B.degree_component i,D.degree_eq_weighted_components d (B.componentDivisor i),
    D.degree_eq_sum,finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [← D.degree_component j]
  exact (D.componentDivisor j).degree_comm_of_reduced d (B.componentDivisor i)
    (D.component j).isReduced_reducedSection (B.component i).isReduced_reducedSection
    j.property.1.1 i.property.1.1

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
