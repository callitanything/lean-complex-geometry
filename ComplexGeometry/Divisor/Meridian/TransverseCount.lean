module

import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection
public import ComplexGeometry.Surface.Intersection.Cycle.Basic
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Intersection.Local.IsolatedLength
import ComplexGeometry.Surface.Intersection.Local.RepeatedIntersection
import ComplexGeometry.Surface.Intersection.Local.TransverseLength

/-!
# Counting transverse intersections and detecting tangency
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace LineCocycle

variable {E X : Type} {ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] (h : finrank ℂ E = 2)
  {L : LineCocycle E X ι} {K : LineCocycle E X κ} {s : L.sections} {t : K.sections}
  (hs : Dense {x | s.val x ≠ 0}) (hf : (commonZeros s t).Finite)

include hs hf in
theorem degree_intersectionCycle_eq :
    (intersectionCycle hf).degree = L.intersectionNumber h K :=
  (degree_intersectionCycle hf).trans (intersectionNumber_eq_sum_localIntersection h hs hf).symm

include hs hf in
theorem intersectionNumber_eq_ncard_iff :
    L.intersectionNumber h K = (commonZeros s t).ncard ↔
      ∀ x ∈ commonZeros s t, Injective ((sectionDifferential s x).prod (sectionDifferential t x)) := by
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq
    (by simp [finrank_prod,h])
  rw [intersectionNumber_eq_sum_commonZeros h hs hf,Set.ncard_eq_toFinset_card _ hf]
  have hc : (hf.toFinset.card : ℤ) = ∑ _ ∈ hf.toFinset, (1 : ℤ) := by simp
  rw [hc]
  constructor
  · intro he x hx
    apply (localIntersection_eq_one_iff e hx.1 hx.2).mp
    have hpos (y : X) (hy : y ∈ hf.toFinset) : (1 : ℤ) ≤ localIntersection s t y := by
      have hh := (isolatedCommonZeroAt_of_finite y hf).pos_iff.mpr (hf.mem_toFinset.mp hy)
      omega
    by_contra hn
    have hh := hpos x (hf.mem_toFinset.mpr hx)
    have hv : (1 : ℤ) < localIntersection s t x := by omega
    exact (Finset.sum_lt_sum hpos ⟨x,hf.mem_toFinset.mpr hx,hv⟩).ne he.symm
  · intro he
    apply Finset.sum_congr rfl
    intro x hx
    have hz := hf.mem_toFinset.mp hx
    rw [(localIntersection_eq_one_iff e hz.1 hz.2).mpr (he x hz),Int.natCast_one]

include hs in
theorem intersectionNumber_of_transverse
    (hi : ∀ x ∈ commonZeros s t, Injective ((sectionDifferential s x).prod (sectionDifferential t x))) :
    L.intersectionNumber h K = (commonZeros s t).ncard := by
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq
    (by simp [finrank_prod,h])
  exact (intersectionNumber_eq_ncard_iff h hs (finite_commonZeros_of_transverse e hi)).mpr hi

include h hs hf in
theorem commonZeros_eq_empty_of_eulerClass_eq_zero (hz : L.eulerClass = 0) :
    commonZeros s t = ∅ := by
  apply (intersectionNumber_eq_zero_iff h hs hf).mp
  simp [intersectionNumber,hz]

end LineCocycle

end ComplexGeometry
