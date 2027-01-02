module

import ComplexGeometry.LineBundle.Meromorphic.RegularRatio
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection

/-!
# A regular level meeting every component away from the pencil base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable {a : M} {x : M}
variable {μ ν : Type*} {L : LineCocycle E M μ} {K : LineCocycle E M ν}

omit [ConnectedSpace M] in
theorem exists_regular_ratio_on_component (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (ha : commonZeros s t = {a}) {v : L.sections} (hv : v.val a ≠ 0)
    (D : IsCompactDivisor v) (C : ↥(divisorComponents v)) :
    ∃ x ∈ C.val, s.val x ≠ 0 ∧
      Surjective (modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x) := by
  obtain ⟨c,hc⟩ := exists_regular_ratio_level s t
  have hh := hp (D.component C) C.property.1.1
  rw [intersectionNumber_comm] at hh
  let w := t - c • s
  have hm : (commonZeros (D.component C).reducedSection w).Nonempty := by
    by_contra he
    have hf := (Set.not_nonempty_iff_eq_empty.mp he) ▸ Set.finite_empty
    exact he ((intersectionNumber_pos_iff d
      (D.component C).isReduced_reducedSection.dense_nonzero hf).mp hh)
  obtain ⟨x,hx,hw⟩ := hm
  have hC := ((D.component C).isReduced_reducedSection.eq_zero_iff x).mp hx
  have ht : t.val x = c * s.val x := sub_eq_zero.mp hw
  have hs : s.val x ≠ 0 := by
    intro hz
    have ha' : x ∈ commonZeros s t := ⟨hz,by rw [ht,hz,mul_zero]⟩
    rw [ha,mem_singleton_iff] at ha'
    exact hv (ha' ▸ IsCompactDivisor.component_zero C hC)
  exact ⟨x,hC,hs,hc x hs ht⟩

end ComplexGeometry.LineCocycle
