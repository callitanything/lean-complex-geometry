module

public import ComplexGeometry.Surface.Divisor.Connected.ConnectedCurveGraph
public import ComplexGeometry.Surface.Divisor.Component.ComponentGenusSum
public import ComplexGeometry.Algebra.IntersectionMatrix.GraphGenus

/-!
# Arithmetic genus zero for connected reduced curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S : Set X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] (d : finrank ℂ E = 2)

namespace IsAnalyticHypersurface

variable (h : IsAnalyticHypersurface E S) (A B : ↥(analyticComponents E S))

open RiemannSphere
open scoped RiemannSphere

/-- The graph is a tree, the components are smooth rational curves,
and distinct components have intersection number at most one. -/
def IsRationalTree : Prop :=
  (curveIntersectionGraph E S).IsTree ∧
  (∀ C : ↥(analyticComponents E S),
    ∃ j : RiemannSphere → X, IsEmbeddedRationalCurve E j ∧ range j = C.val) ∧
  ∀ C D : ↥(analyticComponents E S), C ≠ D →
    (h.component C.property).intersectionNumber d (h.component D.property) ≤ 1

theorem isRationalTree_iff :
    h.IsRationalTree d ↔ (curveIntersectionGraph E S).IsTree ∧
      (∀ C, h.componentGenus C = 0) ∧ ∀ C D, h.componentWeight d C D ≤ 1 := by
  unfold IsRationalTree
  simp_rw [h.componentGenus_eq_zero_iff d]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hu C D ↦ ?_,fun hw C D he ↦ ?_⟩
  · by_cases he : C = D
    · subst D; simp [componentWeight_self]
    rw [h.componentWeight_of_ne d C D he]
    exact hu C D he
  · rw [← h.componentWeight_of_ne d C D he]
    exact hw C D

theorem genus_bound_and_tree [Fintype ↥(analyticComponents E S)] (hc : IsConnected S) :
    (∑ C, h.componentGenus C) + (Nat.card (curveIntersectionGraph E S).edgeSet : ℤ) + 1 -
        (Nat.card ↥(analyticComponents E S) : ℤ) ≤ h.arithmeticGenus ∧
      0 ≤ h.arithmeticGenus ∧ (h.arithmeticGenus = 0 ↔ h.IsRationalTree d) := by
  rw [h.isRationalTree_iff d]
  exact genus_formula_graph (curveIntersectionGraph E S) _ _ _
    (h.connected_curveIntersectionGraph_iff.mpr hc) (h.componentWeight_nonneg d)
    (h.componentWeight_pos_iff_adj d) (h.componentGenus_nonneg d) (h.twice_arithmeticGenus d)

include d in
theorem arithmeticGenus_nonneg (hc : IsConnected S) : 0 ≤ h.arithmeticGenus := by
  let := h.finite_components.fintype
  exact (h.genus_bound_and_tree d hc).2.1

theorem arithmeticGenus_eq_zero_iff (hc : IsConnected S) :
    h.arithmeticGenus = 0 ↔ h.IsRationalTree d := by
  let := h.finite_components.fintype
  exact (h.genus_bound_and_tree d hc).2.2

theorem IsRationalTree.connected (ht : h.IsRationalTree d) : IsConnected S :=
  h.connected_curveIntersectionGraph_iff.mp ht.1.connected

theorem IsRationalTree.no_triple (ht : h.IsRationalTree d) (C : ↥(analyticComponents E S))
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) : A.val ∩ B.val ∩ C.val = ∅ :=
  no_triple_inter_of_acyclic A B C ht.1.isAcyclic hab hac hbc

end IsAnalyticHypersurface

end ComplexGeometry
