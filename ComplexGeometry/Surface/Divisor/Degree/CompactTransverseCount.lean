module

import ComplexGeometry.Surface.Divisor.Degree.CompactProperIntersection
import ComplexGeometry.Surface.Intersection.Local.RepeatedIntersection
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorDegree
import ComplexGeometry.Surface.Intersection.Local.IsolatedLength
import ComplexGeometry.Surface.Intersection.Local.TransverseLength
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Finite transverse intersections with a compact divisor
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

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] in
include D in
theorem finite_commonZeros_of_isolated
    (h : ∀ x ∈ commonZeros s a, IsolatedCommonZeroAt s a x) :
    (commonZeros s a).Finite := by
  apply (D.compact.of_isClosed_subset (isClosed_commonZeros s a) (fun _ hx ↦ hx.1)).finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (h x hx)
  refine ⟨U,ho,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hu,hx⟩)⟩
  exact fun _ hy ↦ hU hy.1 hy.2.1 hy.2.2

theorem degree_eq_ncard_iff (hf : (commonZeros s a).Finite) :
    D.degree d K = (commonZeros s a).ncard ↔
      ∀ x ∈ commonZeros s a, Injective ((sectionDifferential s x).prod (sectionDifferential a x)) := by
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,d])
  rw [D.degree_eq_sum_commonZeros d hf,Set.ncard_eq_toFinset_card _ hf,eq_comm,
    show (hf.toFinset.card : ℤ) = ∑ _ ∈ hf.toFinset, (1 : ℤ) by simp]
  have hh (x : X) (hx : x ∈ hf.toFinset) : (1 : ℤ) ≤ localIntersection s a x := by
    have hp := (isolatedCommonZeroAt_of_finite x hf).pos_iff.mpr (hf.mem_toFinset.mp hx)
    omega
  rw [Finset.sum_eq_sum_iff_of_le hh]
  simp only [Set.Finite.mem_toFinset]
  apply forall_congr'
  intro x
  refine forall_congr' fun hx ↦ ?_
  rw [← localIntersection_eq_one_iff e hx.1 hx.2]
  omega

theorem degree_of_transverse
    (h : ∀ x ∈ commonZeros s a, Injective ((sectionDifferential s x).prod (sectionDifferential a x))) :
    D.degree d K = (commonZeros s a).ncard := by
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,d])
  exact (D.degree_eq_ncard_iff d (D.finite_commonZeros_of_isolated fun x hx ↦
    isolatedCommonZeroAt_of_transverse e (h x hx))).mpr h

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
