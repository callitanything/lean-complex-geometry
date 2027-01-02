module

import ComplexGeometry.Surface.Elliptic.Component.FiberNodes
public import ComplexGeometry.Surface.Elliptic.FiberType
import ComplexGeometry.Surface.Elliptic.Component.LargeGraphClassification
public import ComplexGeometry.Curve.Branch.OrdinaryDoublePoint
public import ComplexGeometry.Surface.Divisor.Connected.ConnectedCurveGraph
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Elliptic.Component.FiberGraph

/-! # Classification of elliptic fibers with at least four components -/

@[expose] public noncomputable section

open Function Set IsManifold
open scoped ContDiff Manifold Topology Classical

namespace ComplexGeometry.IsEllipticFibration

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)

/-- The primitive graph of a relatively minimal elliptic fiber with at least
four components has a unique listed shape. Its actual weights have the common
multiplicity factor, its edges are distinct nodal intersections, and all other
points are regular on the reduced support. The type names classify the stated
graph data; comparison with a separate definition of Kodaira types is not asserted. -/
theorem component_graph_large_classification (hm : IsRelativelyMinimal E p)
    (hcard : 4 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    ∃! kind : IntersectionMatrix.LargeGraphKind,
      IntersectionMatrix.LargeGraphShape G D.primitiveWeight kind ∧
      (∀ i, D.weight i = D.multiplicity * D.primitiveWeight i) ∧
      (∀ x ∈ p ⁻¹' {b},
        (∀ i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)),
          x ∈ i.val → x ∈ j.val → i = j) →
        x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b})) ∧
      (∀ i j, G.Adj i j → ∃ x, i.val ∩ j.val = {x} ∧
        localIntersection (D.component i).reducedSection (D.component j).reducedSection x = 1 ∧
        Injective ((sectionDifferential (D.component i).reducedSection x).prod
          (sectionDifferential (D.component j).reducedSection x)) ∧
        IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x) ∧
      ∀ (i j k l : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))),
        i ≠ j → k ≠ l → ∀ x,
        x ∈ i.val → x ∈ j.val → x ∈ k.val → x ∈ l.val →
        (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  dsimp only
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
  have hconn : G.Connected := f.component_graph_connected b
  let : Nonempty ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := hconn.nonempty
  obtain ⟨kind,hshape⟩ := IntersectionMatrix.exists_large_graph_shape G D.primitiveWeight
    (f.primitive_weight_balanced b hm (by omega : 3 ≤ _)) (fun i ↦ D.primitiveWeight_pos i)
    hconn (IntersectionMatrix.gcd_primitive D.weight_pos) (by simpa [Nat.card_eq_fintype_card] using hcard)
  refine ⟨kind,⟨hshape,?_,?_,?_,?_⟩,?_⟩
  · intro i
    exact (D.multiplicity_mul_primitiveWeight i).symm
  · intro x hx hu
    exact f.component_graph_regular_of_unique_component b hm (by omega) x hx hu
  · intro i j hij
    exact f.component_graph_edge_node b hm hcard i j hij
  · intro i j k l hij hkl x hi hj hk hl
    exact f.component_edges_same_of_common_point b hm hcard i j k l hij hkl x hi hj hk hl
  · intro other hother
    exact IntersectionMatrix.LargeGraphShape.unique G D.primitiveWeight hother.1 hshape

/-- The listed large graph shape determines a unique Kodaira type name. -/
theorem component_graph_large_kodaira_type (hm : IsRelativelyMinimal E p)
    (hcard : 4 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    ∃! ty : KodairaFiberType,
      ∃ kind, kind.toKodairaFiberType = ty ∧
        IntersectionMatrix.LargeGraphShape G D.primitiveWeight kind := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
  obtain ⟨kind,⟨hshape,_,_,_,_⟩,_⟩ := f.component_graph_large_classification b hm hcard
  refine ⟨kind.toKodairaFiberType,⟨kind,rfl,hshape⟩,?_⟩
  intro other ⟨otherKind,he,hother⟩
  have hk := IntersectionMatrix.LargeGraphShape.unique G D.primitiveWeight hother hshape
  rw [hk] at he
  exact he.symm

end ComplexGeometry.IsEllipticFibration
