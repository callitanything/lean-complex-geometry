module

import ComplexGeometry.Surface.Anticanonical.CriticalSet
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Section.Differential.Bracket
public import ComplexGeometry.LineBundle.Section.Jacobian.Section
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Divisor.DefiningSection.Transport
import ComplexGeometry.Surface.Anticanonical.TransverseSection
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection
import ComplexGeometry.Surface.Anticanonical.Cubic

/-!
# The total critical length of an anticanonical pencil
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
variable {a : M} {u : (H.power 2).sections} {x : M}
variable {v : (H.power 3).sections}
variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (e : (H.weightedJacobianLine 2).Iso (H.power 3))
    (he : v = e.sectionsEquiv (weightedJacobian k s t u))



omit [ConnectedSpace M] in
include hu in
theorem intersectionNumber_cubic_quartic (hk : (canonicalLine E M).intersectionNumber d H = -1) :
    (H.power 3).intersectionNumber d (H.weightedJacobianLine 3) = 12 := by
  rw [weightedJacobianLine,intersectionNumber_power_left,
    intersectionNumber_tensor_right,intersectionNumber_power_right,
    intersectionNumber_comm d H (canonicalLine E M),hk,hu]
  norm_num

include hu hp hs hn ha hv he

theorem finite_critical_set_of_pencil :
    {x | x ≠ a ∧ sectionBracket s t x = 0}.Finite := by
  rw [← commonZeros_cubic_quartic hu hp hs hn ha hv k e he]
  exact finite_commonZeros_cubic_quartic hu hp hs hn ha hv k e he

theorem sum_localIntersection_critical_set (hk : (canonicalLine E M).intersectionNumber d H = -1)
    (hf : {x | x ≠ a ∧ sectionBracket s t x = 0}.Finite) :
    ∑ x ∈ hf.toFinset, (localIntersection v (weightedJacobian k s t v) x : ℤ) = 12 := by
  have hf' := finite_commonZeros_cubic_quartic hu hp hs hn ha hv k e he
  have ht : hf.toFinset = hf'.toFinset := by
    ext x
    rw [Set.Finite.mem_toFinset,Set.Finite.mem_toFinset,
      commonZeros_cubic_quartic hu hp hs hn ha hv k e he]
  have hd : Dense {x | v.val x ≠ 0} := by
    rw [he]
    exact ((isDefiningSection_weightedJacobian hu hp hs hn ha hv k).map_iso e).dense_ne_zero
  rw [ht,← intersectionNumber_eq_sum_commonZeros d hd hf']
  exact intersectionNumber_cubic_quartic hu hk

end ComplexGeometry.LineCocycle
