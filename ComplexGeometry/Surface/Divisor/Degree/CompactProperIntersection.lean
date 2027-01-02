module

import ComplexGeometry.Surface.Normalization.Branch.CompactBranchDegree
import ComplexGeometry.Surface.Normalization.Local.LocalComponentSum
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorDegree
import ComplexGeometry.Surface.Intersection.Local.IsolatedLength
import ComplexGeometry.Divisor.Component.NegativeRestriction

/-!
# Intersection lengths on compact curves without a compact ambient surface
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
  (hf : (commonZeros s a).Finite)

include hf

theorem degree_eq_sum_commonZeros :
    D.degree d K = ∑ x ∈ hf.toFinset, (localIntersection s a x : ℤ) := by
  let := D.finite.fintype
  rw [D.degree_eq_sum]
  have he (j : ↥(divisorComponents s)) :
      K.degreeOnCurve (D.normalization j d).holomorphic =
        ∑ x ∈ hf.toFinset, (localIntersection (D.component j).reducedSection a x : ℤ) := by
    apply (D.normalization j d).isNormalization.degree_eq_sum_localIntersection d
      (D.component j).isReduced_reducedSection hf
    intro x hx
    exact ⟨component_zero j (((D.component j).isReduced_reducedSection.eq_zero_iff x).mp hx.1),
      hx.2⟩
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [D.localIntersection_eq_sum d (isolatedCommonZeroAt_of_finite x hf)]
  simp only [Nat.cast_sum,Nat.cast_mul]

theorem degree_eq_sum_localIntersection :
    D.degree d K = ∑ᶠ x : X, (localIntersection s a x : ℤ) := by
  rw [D.degree_eq_sum_commonZeros d hf]
  symm
  apply finsum_eq_sum_of_support_subset
  intro x hx
  exact hf.mem_toFinset.mpr (Classical.byContradiction fun hn ↦
    hx (by simp [localIntersection_eq_zero s a x hn]))

theorem ncard_commonZeros_le_degree : ((commonZeros s a).ncard : ℤ) ≤ D.degree d K := by
  rw [D.degree_eq_sum_commonZeros d hf,Set.ncard_eq_toFinset_card _ hf]
  have hh (x : X) (hx : x ∈ hf.toFinset) : (1 : ℤ) ≤ localIntersection s a x := by
    have hp := (isolatedCommonZeroAt_of_finite x hf).pos_iff.mpr (hf.mem_toFinset.mp hx)
    omega
  simpa using Finset.sum_le_sum hh

theorem degree_nonneg : 0 ≤ D.degree d K :=
  (Int.natCast_nonneg _).trans (D.ncard_commonZeros_le_degree d hf)

theorem degree_pos_iff : 0 < D.degree d K ↔ (commonZeros s a).Nonempty := by
  constructor
  · intro h
    by_contra hn
    rw [D.degree_eq_sum_commonZeros d hf,Finset.sum_eq_zero
      (fun x hx ↦ (hn ⟨x,hf.mem_toFinset.mp hx⟩).elim)] at h
    exact h.false
  · intro h
    exact lt_of_lt_of_le (Int.natCast_pos.mpr ((Set.ncard_pos hf).mpr h))
      (D.ncard_commonZeros_le_degree d hf)

theorem degree_eq_zero_iff : D.degree d K = 0 ↔ commonZeros s a = ∅ := by
  rw [← not_nonempty_iff_eq_empty,← D.degree_pos_iff d hf]
  have := D.degree_nonneg d hf
  omega

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
