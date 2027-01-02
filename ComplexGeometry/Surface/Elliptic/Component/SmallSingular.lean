module

import ComplexGeometry.Surface.Elliptic.Multiple.ReducibleLocalModels
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.AnalyticSet.Component.ComponentRegularLocus
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Elliptic.Component.FiberNodes

/-! # Singular loci of reducible elliptic fibers -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.IsEllipticFibration
open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)

/-- The singular points of a reducible relatively minimal fiber are exactly
the points lying on two distinct components. -/
theorem singular_iff_component_intersection (hm : IsRelativelyMinimal E p)
    (hcard : 2 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (x : X) :
    x ∈ (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) ↔
    ∃ i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)),
      i ≠ j ∧ x ∈ i.val ∧ x ∈ j.val := by
  constructor
  · intro hx
    exact f.singular_point_on_component_intersection b hm hcard x hx.1 hx.2
  · rintro ⟨i,j,hij,hi,hj⟩
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    have hxzero : (fiberDivisorSection f.holomorphic b).val x = 0 := i.property.1.2 hi
    have hx : x ∈ p ⁻¹' {b} := by
      rw [← fiberDivisor_support f.holomorphic b]
      exact hxzero
    refine ⟨hx,?_⟩
    intro hr
    have hr' : x ∈ hypersurfaceRegularLocus E {y | (fiberDivisorSection f.holomorphic b).val y = 0} := by
      rwa [fiberDivisor_support f.holomorphic b]
    exact hij (Subtype.ext (D.hypersurface.eq_component_of_regular i.property j.property hr' hi hj))

/-- For two components the singular locus is their intersection. -/
theorem two_components_singular_set (hm : IsRelativelyMinimal E p)
    (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) (hij : i ≠ j)
    (hcover : ∀ a, a = i ∨ a = j) :
    (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) = i.val ∩ j.val := by
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let : Nontrivial ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := ⟨⟨i,j,hij⟩⟩
  have hcard : 2 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  ext x
  rw [f.singular_iff_component_intersection b hm hcard x]
  constructor
  · rintro ⟨a,c,hac,ha,hc⟩
    rcases hcover a with rfl | rfl <;> rcases hcover c with rfl | rfl <;> simp_all
  · rintro ⟨hi,hj⟩
    exact ⟨i,j,hij,hi,hj⟩

/-- For three components the singular locus is the union of pair intersections. -/
theorem three_components_singular_set (hm : IsRelativelyMinimal E p)
    (i j k : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcover : ∀ a, a = i ∨ a = j ∨ a = k) :
    (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) =
      (i.val ∩ j.val) ∪ (i.val ∩ k.val) ∪ (j.val ∩ k.val) := by
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let : Nontrivial ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := ⟨⟨i,j,hij⟩⟩
  have hcard : 2 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  ext x
  rw [f.singular_iff_component_intersection b hm hcard x]
  simp only [mem_union,mem_inter_iff]
  constructor
  · rintro ⟨a,c,hac,ha,hc⟩
    rcases hcover a with rfl | rfl | rfl <;> rcases hcover c with rfl | rfl | rfl <;> simp_all
  · rintro ((⟨hi,hj⟩ | ⟨hi,hk⟩) | ⟨hj,hk⟩)
    · exact ⟨i,j,hij,hi,hj⟩
    · exact ⟨i,k,hik,hi,hk⟩
    · exact ⟨j,k,hjk,hj,hk⟩

omit [CompactSpace X] [T2Space X] in
/-- The listed components give the actual component count. -/
theorem two_components_card
    (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) (hij : i ≠ j)
    (hcover : ∀ a, a = i ∨ a = j) :
    Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) = 2 := by
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  rw [Nat.card_eq_fintype_card,← Finset.card_univ]
  apply Finset.card_eq_two.mpr
  refine ⟨i,j,hij,?_⟩
  ext a
  simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
  exact hcover a

omit [CompactSpace X] [T2Space X] in
/-- The listed components give the actual component count. -/
theorem three_components_card
    (i j k : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcover : ∀ a, a = i ∨ a = j ∨ a = k) :
    Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) = 3 := by
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  rw [Nat.card_eq_fintype_card,← Finset.card_univ]
  apply Finset.card_eq_three.mpr
  refine ⟨i,j,k,hij,hik,hjk,?_⟩
  ext a
  simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
  exact hcover a

end ComplexGeometry.IsEllipticFibration
