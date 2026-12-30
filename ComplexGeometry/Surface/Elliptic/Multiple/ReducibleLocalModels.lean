module

public import ComplexGeometry.Curve.Branch.LocalModelIncompatibility
public import ComplexGeometry.Surface.Elliptic.Component.NormalForm
public import ComplexGeometry.Surface.Elliptic.Component.FibreNodes
public import ComplexGeometry.Surface.Elliptic.Nodal.MultipleFibreNodes

/-! # Nodal local models for reducible multiple fibres -/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped Topology ContDiff Manifold
namespace ComplexGeometry

namespace IsEllipticFibration
open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)

/-- On a fibre with at least two components, every singular point lies on
at least two distinct components. -/
theorem singular_point_on_component_intersection (hm : IsRelativelyMinimal E p)
    (hcard : 2 ≤ Nat.card ↥(divisorComponents (fibreDivisorSection f.holomorphic b)))
    (x : X) (hx : x ∈ p ⁻¹' {b}) (hs : x ∉ hypersurfaceRegularLocus E (p ⁻¹' {b})) :
    ∃ i j : ↥(divisorComponents (fibreDivisorSection f.holomorphic b)),
      i ≠ j ∧ x ∈ i.val ∧ x ∈ j.val := by
  classical
  by_contra hn
  apply hs
  apply f.component_graph_regular_of_unique_component b hm hcard x hx
  intro i j hi hj
  by_contra hij
  exact hn ⟨i,j,hij,hi,hj⟩

/-- A common point of distinct components of a multiple fibre is a node. -/
theorem multiple_common_component_point_node (hm : IsRelativelyMinimal E p)
    (hmult : let D := isCompactDivisor_of_connected_fibres f.holomorphic b f.proper f.connected
      let := D.finite.fintype
      1 < D.multiplicity)
    (i j : ↥(divisorComponents (fibreDivisorSection f.holomorphic b))) (hij : i ≠ j)
    (x : X) (hxi : x ∈ i.val) (hxj : x ∈ j.val) :
    IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x := by
  let D := isCompactDivisor_of_connected_fibres f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  have hxzero : (fibreDivisorSection f.holomorphic b).val x = 0 := i.property.1.2 hxi
  have hxS : x ∈ {y | (fibreDivisorSection f.holomorphic b).val y = 0} := hxzero
  have hx : p x = b := by
    have hx' : x ∈ p ⁻¹' {b} := by rwa [← fibreDivisor_support f.holomorphic b]
    exact hx'
  have hnot : ¬ IsHolomorphicSliceAt ℂ ℂ E (p ⁻¹' {b}) x := by
    intro hs
    have hs' : IsHolomorphicSliceAt ℂ ℂ E {y | (fibreDivisorSection f.holomorphic b).val y = 0} x := by
      rwa [fibreDivisor_support f.holomorphic b]
    have hr := (D.hypersurface.slice_iff_mem_regularLocus f.dimension hxS).mp hs'
    exact hij (Subtype.ext (D.hypersurface.eq_component_of_regular i.property j.property hr hxi hxj))
  let : CompactSpace B := f.surjective.compactSpace f.holomorphic.continuous
  have hp : IsPreconnected (univ : Set B) := f.surjective.range_eq ▸ isPreconnected_range f.holomorphic.continuous
  let : PreconnectedSpace B := ⟨hp⟩
  let : ConnectedSpace B := ⟨f.nonempty⟩
  obtain ⟨e,c,hd,_,hg⟩ := f.exists_regularFibre
  exact (D.smooth_or_node_of_genus_one f.holomorphic b f.connected hm hmult e c hd hg hx).resolve_left hnot

/-- A two-component multiple fibre has two distinct nodal intersections. -/
theorem multiple_two_components_nodes (hm : IsRelativelyMinimal E p)
    (hmult : let D := isCompactDivisor_of_connected_fibres f.holomorphic b f.proper f.connected
      let := D.finite.fintype
      1 < D.multiplicity)
    (i j : ↥(divisorComponents (fibreDivisorSection f.holomorphic b))) (hij : i ≠ j)
    (hcover : ∀ a, a = i ∨ a = j) :
    ∃ x y, x ≠ y ∧ i.val ∩ j.val = {x,y} ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x ∧ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) y := by
  rcases f.two_components_normal_form_or_nodes b hm i j hij hcover with
    ⟨x,q,hset,hq,hq0,hform⟩ | hnodes
  · have hx : x ∈ i.val ∩ j.val := by rw [hset]; simp
    exact (not_node_of_tacnode hq hq0 hform (f.multiple_common_component_point_node b hm hmult i j hij x hx.1 hx.2)).elim
  · exact hnodes

/-- A three-component multiple fibre has three distinct nodal intersections. -/
theorem multiple_three_components_nodes (hm : IsRelativelyMinimal E p)
    (hmult : let D := isCompactDivisor_of_connected_fibres f.holomorphic b f.proper f.connected
      let := D.finite.fintype
      1 < D.multiplicity)
    (i j k : ↥(divisorComponents (fibreDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcover : ∀ a, a = i ∨ a = j ∨ a = k) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ i.val ∩ j.val = {x} ∧
      i.val ∩ k.val = {y} ∧ j.val ∩ k.val = {z} ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) y ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) z := by
  rcases f.three_components_normal_form_or_nodes b hm i j k hij hik hjk hcover with
    ⟨x,q,hijx,_,_,hq,hq0,hform⟩ | hnodes
  · have hx : x ∈ i.val ∩ j.val := by rw [hijx]; simp
    exact (not_node_of_three_lines hq hq0 hform
      (f.multiple_common_component_point_node b hm hmult i j hij x hx.1 hx.2)).elim
  · exact hnodes

end IsEllipticFibration

end ComplexGeometry
