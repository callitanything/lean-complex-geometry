module

import ComplexGeometry.Surface.Elliptic.Component.FiberGraph
import ComplexGeometry.Algebra.IntersectionMatrix.BalancedDegree
public import ComplexGeometry.Surface.Divisor.Connected.ConnectedCurveGraph
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality

/-! # Degree-four component graphs of elliptic fibers -/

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

/-- Each component of a relatively minimal fiber with at least three
components meets at most four distinct components. -/
theorem component_graph_degree_le_four (hm : IsRelativelyMinimal E p)
    (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    (curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}).degree i ≤ 4 := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  exact IntersectionMatrix.degree_le_four _ D.primitiveWeight
    (f.primitive_weight_balanced b hm hcard) (fun j ↦ D.primitiveWeight_pos j) i

/-- If one component meets four others, every component is the central
component or meets it, and the four neighboring components are leaves. -/
theorem component_graph_degree_four (hm : IsRelativelyMinimal E p)
    (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    G.degree i = 4 →
      (∀ j, j = i ∨ G.Adj i j) ∧
      (∀ j, G.Adj i j → D.primitiveWeight i = 2 * D.primitiveWeight j ∧
        ∀ k, G.Adj j k → k = i) := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
  intro hdeg
  constructor
  · exact IntersectionMatrix.degree_four_graph_is_star G D.primitiveWeight
      (f.primitive_weight_balanced b hm hcard) (fun j ↦ D.primitiveWeight_pos j)
      (f.component_graph_connected b) i hdeg
  · intro j hj
    exact IntersectionMatrix.degree_four_neighbors_are_leaves G D.primitiveWeight
      (f.primitive_weight_balanced b hm hcard) (fun j ↦ D.primitiveWeight_pos j) i hdeg hj

end ComplexGeometry.IsEllipticFibration
