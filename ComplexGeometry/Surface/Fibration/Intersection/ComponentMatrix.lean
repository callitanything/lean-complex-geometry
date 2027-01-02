module

public import ComplexGeometry.Surface.Divisor.Component.WeightedDegree
public import ComplexGeometry.Surface.Divisor.Connected.ConnectedCurveGraph
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeSymmetry
import ComplexGeometry.Surface.Divisor.Degree.CompactProperIntersection
import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness

/-!
# The integral intersection matrix of a compact divisor on a complex surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle Matrix

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))
  [T2Space X] (d : finrank ℂ E = 2)

/-- The intersection numbers of reduced components, including their
self-intersections. No compactness of the ambient surface is required. -/
def componentMatrix : Matrix ↥(divisorComponents s) ↥(divisorComponents s) ℤ :=
  Matrix.of fun i j ↦ (D.componentDivisor i).degree d (D.component j).reducedLine

theorem componentMatrix_apply (i j : ↥(divisorComponents s)) :
    D.componentMatrix d i j = (D.componentDivisor i).degree d (D.component j).reducedLine := rfl

theorem componentMatrix_isSymm : (D.componentMatrix d).IsSymm :=
  IsSymm.ext fun i j ↦ (D.componentDivisor j).degree_comm d (D.componentDivisor i)

theorem componentMatrix_of_compact [CompactSpace X] (i j : ↥(divisorComponents s)) :
    D.componentMatrix d i j = (D.component i).intersectionNumber d (D.component j) := by
  rw [componentMatrix_apply,degree_eq_intersectionNumber]
  exact LineCocycle.intersectionNumber_comm _ _ _

theorem componentMatrix_eq_sum (i j : ↥(divisorComponents s)) (hne : i ≠ j) :
    D.componentMatrix d i j =
      ∑ᶠ x : X, (localIntersection (D.component i).reducedSection
        (D.component j).reducedSection x : ℤ) := by
  have hf := D.finite_inter_components i d j hne
  rw [← (D.component i).commonZeros_reducedSection (D.component j)] at hf
  exact (D.componentDivisor i).degree_eq_sum_localIntersection d hf

theorem componentMatrix_nonneg (i j : ↥(divisorComponents s)) (hne : i ≠ j) :
    0 ≤ D.componentMatrix d i j := by
  have hf := D.finite_inter_components i d j hne
  rw [← (D.component i).commonZeros_reducedSection (D.component j)] at hf
  exact (D.componentDivisor i).degree_nonneg d hf

theorem componentMatrix_pos_iff (i j : ↥(divisorComponents s)) (hne : i ≠ j) :
    0 < D.componentMatrix d i j ↔ (i.val ∩ j.val).Nonempty := by
  have hf := D.finite_inter_components i d j hne
  rw [← (D.component i).commonZeros_reducedSection (D.component j)] at hf ⊢
  exact (D.componentDivisor i).degree_pos_iff d hf

theorem componentMatrix_pos (i j : ↥(divisorComponents s))
    (h : (curveIntersectionGraph E {x | s.val x = 0}).Adj i j) :
    0 < D.componentMatrix d i j :=
  (D.componentMatrix_pos_iff d i j h.1).mpr h.2

variable [Fintype ↥(divisorComponents s)]

/-- Expand against a divisor supported on these components. -/
theorem componentMatrix_mulVec (h : {x | a.val x = 0} ⊆ {x | s.val x = 0}) :
    D.componentMatrix d *ᵥ (fun j ↦ (D.weightOn j a : ℤ)) =
      fun i ↦ (D.componentDivisor i).degree d K := by
  funext i
  rw [(D.componentDivisor i).degree_comm d (D.of_subset h),
    D.degree_eq_sum_of_subset d h]
  apply Finset.sum_congr rfl
  intro j _
  change D.componentMatrix d i j * (D.weightOn j a : ℤ) = _
  rw [D.componentMatrix_apply,(D.componentDivisor i).degree_comm d (D.componentDivisor j),
    D.degree_component,mul_comm]

theorem degree_weighted_pair (u v : ↥(divisorComponents s) → ℕ) :
    (D.weightedDivisor v).degree d (weightedTensor D.equations.line u) =
      (fun i ↦ (v i : ℤ)) ⬝ᵥ D.componentMatrix d *ᵥ (fun j ↦ (u j : ℤ)) := by
  have he := D.componentMatrix_mulVec d (D.weighted_subset u)
  simp only [D.weightOn_weighted] at he
  rw [D.degree_weighted,he]
  rfl

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
