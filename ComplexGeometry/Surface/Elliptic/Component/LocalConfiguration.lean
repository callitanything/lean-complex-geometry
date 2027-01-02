module

import ComplexGeometry.Surface.Elliptic.Component.PairIntersection
import ComplexGeometry.Surface.Fibration.Intersection.ComponentNode
public import ComplexGeometry.Curve.Branch.OrdinaryDoublePoint
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection

/-!
# Local configurations of elliptic fibers with two or three components

The ordinary double points are stated for the actual fiber, not just for
individual pairs of components.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)

/-- Every component of a reducible relatively minimal elliptic fiber is
an embedded rational curve, hence a smooth hypersurface. -/
theorem component_smooth_of_reducible (hm : IsRelativelyMinimal E p)
    (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) (hij : i ≠ j) :
    IsSmoothHypersurface ℂ E i.val := by
  let : Nontrivial ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := ⟨⟨i,j,hij⟩⟩
  obtain ⟨_,_,v,hv,hrange⟩ := f.component_of_reducible b hm i
  rw [← hrange]
  exact hv.isSmoothHypersurface f.dimension

/-- With exactly two components, the fiber has either a single
nontransverse intersection of local length two or two ordinary nodes. -/
theorem two_components_local_alternatives (hm : IsRelativelyMinimal E p)
    (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) (hij : i ≠ j)
    (hcover : ∀ k, k = i ∨ k = j) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    (∃ x, i.val ∩ j.val = {x} ∧
      localIntersection (D.component i).reducedSection (D.component j).reducedSection x = 2 ∧
      ¬ Injective ((sectionDifferential (D.component i).reducedSection x).prod
        (sectionDifferential (D.component j).reducedSection x))) ∨
    (∃ x y, x ≠ y ∧ i.val ∩ j.val = {x,y} ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x ∧ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) y) := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  have htwo := f.two_components_intersection_eq_two b hm i j hij hcover
  have h := D.two_component_local_alternatives f.dimension i j hij hcover htwo
  rw [fiberDivisor_support] at h
  exact h

/-- With exactly three components, their three pairwise intersections are
either one common point or three ordinary nodes of the actual fiber. -/
theorem three_components_local_alternatives (hm : IsRelativelyMinimal E p)
    (i j k : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcover : ∀ a, a = i ∨ a = j ∨ a = k) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    ∃ x y z, i.val ∩ j.val = {x} ∧ i.val ∩ k.val = {y} ∧ j.val ∩ k.val = {z} ∧
      ((x = y ∧ y = z ∧
          Injective ((sectionDifferential (D.component i).reducedSection x).prod
            (sectionDifferential (D.component j).reducedSection x)) ∧
          Injective ((sectionDifferential (D.component i).reducedSection y).prod
            (sectionDifferential (D.component k).reducedSection y)) ∧
          Injective ((sectionDifferential (D.component j).reducedSection z).prod
            (sectionDifferential (D.component k).reducedSection z))) ∨
        (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
          IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x ∧
          IsOrdinaryDoublePointAt E (p ⁻¹' {b}) y ∧
          IsOrdinaryDoublePointAt E (p ⁻¹' {b}) z)) := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  have ht := f.three_components_form_triangle b hm i j k hij hik hjk hcover
  have h := D.three_component_local_alternatives f.dimension i j k hij hik hjk hcover
    ht.2.1 ht.2.2.1 ht.2.2.2
  rw [fiberDivisor_support] at h
  exact h

end ComplexGeometry.IsEllipticFibration
