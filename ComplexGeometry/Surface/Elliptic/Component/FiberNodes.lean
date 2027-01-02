module

import ComplexGeometry.Surface.Elliptic.Component.FiberGraph
import ComplexGeometry.Surface.Elliptic.Component.LocalConfiguration
import ComplexGeometry.Surface.Fibration.Intersection.ComponentNode
public import ComplexGeometry.Curve.Branch.OrdinaryDoublePoint
public import ComplexGeometry.Surface.Divisor.Connected.ConnectedCurveGraph
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Divisor.Reduced.ReducedMultiplicity
import ComplexGeometry.Surface.Divisor.Component.LocalSupport
import ComplexGeometry.Surface.Elliptic.Component.PairIntersection
import ComplexGeometry.Surface.Fibration.Intersection.ComponentLocal
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection

/-! # Nodal intersections in elliptic fibers with at least four components -/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology Classical

namespace ComplexGeometry.IsEllipticFibration

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)

/-- Three distinct components of a fiber with at least four components have
no common point. -/
theorem no_triple_component_point (hm : IsRelativelyMinimal E p)
    (hcard : 4 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i j k : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ ∃ x, x ∈ i.val ∧ x ∈ j.val ∧ x ∈ k.val := by
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  rintro ⟨x,hxi,hxj,hxk⟩
  have ha := (D.componentMatrix_pos_iff f.dimension i j hij).mpr ⟨x,hxi,hxj⟩
  have hb := (D.componentMatrix_pos_iff f.dimension i k hik).mpr ⟨x,hxi,hxk⟩
  have hc := (D.componentMatrix_pos_iff f.dimension j k hjk).mpr ⟨x,hxj,hxk⟩
  have hall := (f.three_component_triangle b hm i j k hij hik hjk ha hb hc).1
  have hsub : (Finset.univ : Finset ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) ⊆ {i,j,k} := by
    intro t _
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact hall t
  have hle : Fintype.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) ≤ 3 := by
    simpa using (Finset.card_le_card hsub).trans (Finset.card_le_three (a := i) (b := j) (c := k))
  have hcard' : 4 ≤ Fintype.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := by
    simpa [Nat.card_eq_fintype_card] using hcard
  omega

/-- Every edge of a fiber graph with at least four components is a unique
transverse intersection of local length one and a node of the fiber. -/
theorem component_graph_edge_node (hm : IsRelativelyMinimal E p)
    (hcard : 4 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hadj : (curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}).Adj i j) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    ∃ x, i.val ∩ j.val = {x} ∧
      localIntersection (D.component i).reducedSection (D.component j).reducedSection x = 1 ∧
      Injective ((sectionDifferential (D.component i).reducedSection x).prod
        (sectionDifferential (D.component j).reducedSection x)) ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  have hij : i ≠ j := hadj.1
  have hone : D.componentMatrix f.dimension i j = 1 := by
    have h := f.componentMatrix_eq_adjacency b hm (by omega : 3 ≤ _) i j hij
    simpa [hadj] using h
  obtain ⟨x,hset,hlength,htrans⟩ := D.component_intersection_one f.dimension i j hij hone
  have hx : x ∈ i.val ∩ j.val := by rw [hset]; simp
  have hloc : ∀ᶠ y in 𝓝 x,
      ((fiberDivisorSection f.holomorphic b).val y = 0 ↔ y ∈ i.val ∨ y ∈ j.val) := by
    filter_upwards [D.eventually_support_iff_components_at x] with y hy
    rw [hy]
    constructor
    · rintro ⟨k,hkx,hky⟩
      by_cases hki : k = i
      · exact .inl (hki ▸ hky)
      · by_cases hkj : k = j
        · exact .inr (hkj ▸ hky)
        · exact (f.no_triple_component_point b hm hcard i j k hij (Ne.symm hki) (Ne.symm hkj)
            ⟨x,hx.1,hx.2,hkx⟩).elim
    · rintro (hi | hj)
      · exact ⟨i,hx.1,hi⟩
      · exact ⟨j,hx.2,hj⟩
  have hnode := D.node_of_locally_two_components f.dimension i j x hx hloc htrans
  rw [fiberDivisor_support] at hnode
  exact ⟨x,hset,hlength,htrans,hnode⟩

/-- A point on a single component is a smooth point of the reduced fiber. -/
theorem component_graph_regular_of_unique_component (hm : IsRelativelyMinimal E p)
    (hcard : 2 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (x : X) (hx : x ∈ p ⁻¹' {b})
    (hunique : ∀ i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)),
      x ∈ i.val → x ∈ j.val → i = j) :
    x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b}) := by
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  have hxzero : (fiberDivisorSection f.holomorphic b).val x = 0 := by
    have hx' : x ∈ {y | (fiberDivisorSection f.holomorphic b).val y = 0} := by
      rw [fiberDivisor_support]
      exact hx
    exact hx'
  obtain ⟨i,hi⟩ := D.exists_component hxzero
  have hc : 1 < Fintype.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := by
    have : 2 ≤ Fintype.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := by
      simpa [Nat.card_eq_fintype_card] using hcard
    omega
  let : Nontrivial ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) :=
    Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨j,hij⟩ := exists_ne i
  obtain ⟨e,-⟩ := f.regular_genus
  have hreg := ((f.component_smooth_of_reducible b hm i j (Ne.symm hij)).slice x hi).mem_hypersurfaceRegularLocus e hi
  obtain ⟨_,g,hg,heq,d,hd0,hd,hord⟩ := hreg
  refine ⟨hx,g,hg,?_,d,hd0,hd,hord⟩
  filter_upwards [D.eventually_support_iff_components_at x,heq] with y hy he
  have hs : y ∈ p ⁻¹' {b} ↔ y ∈ i.val := by
    rw [← fiberDivisor_support f.holomorphic b]
    change (fiberDivisorSection f.holomorphic b).val y = 0 ↔ y ∈ i.val
    rw [hy]
    constructor
    · rintro ⟨k,hkx,hky⟩
      exact hunique k i hkx hi ▸ hky
    · exact fun h ↦ ⟨i,hi,h⟩
  exact hs.trans he

/-- Two edges meeting at the same point have the same unordered endpoints. -/
theorem component_edges_same_of_common_point (hm : IsRelativelyMinimal E p)
    (hcard : 4 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i j k l : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hkl : k ≠ l) (x : X)
    (hi : x ∈ i.val) (hj : x ∈ j.val) (hk : x ∈ k.val) (hl : x ∈ l.val) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hki : k = i ∨ k = j := by
    by_contra h
    have hki : k ≠ i := fun he ↦ h (.inl he)
    have hkj : k ≠ j := fun he ↦ h (.inr he)
    exact f.no_triple_component_point b hm hcard i j k hij (Ne.symm hki) (Ne.symm hkj)
      ⟨x,hi,hj,hk⟩
  have hli : l = i ∨ l = j := by
    by_contra h
    have hli : l ≠ i := fun he ↦ h (.inl he)
    have hlj : l ≠ j := fun he ↦ h (.inr he)
    exact f.no_triple_component_point b hm hcard i j l hij (Ne.symm hli) (Ne.symm hlj)
      ⟨x,hi,hj,hl⟩
  rcases hki with rfl | rfl <;> rcases hli with rfl | rfl <;> simp_all

end ComplexGeometry.IsEllipticFibration
