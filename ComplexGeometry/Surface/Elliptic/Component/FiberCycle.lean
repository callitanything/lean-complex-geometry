module

import ComplexGeometry.Algebra.IntersectionMatrix.BalancedClassification
public import ComplexGeometry.Surface.Divisor.Connected.ConnectedCurveGraph
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Elliptic.Component.FiberGraph

/-! # Cycle and four-branch cases for elliptic fiber component graphs -/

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

/-- If all component degrees are at most two, the component graph is a
spanning cycle and all primitive multiplicities are one. -/
theorem component_graph_cycle (hm : IsRelativelyMinimal E p)
    (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    (∀ i, G.degree i ≤ 2) →
      (∃ (i : _) (p : G.Walk i i), p.IsCycle ∧ ∀ j, j ∈ p.support) ∧
      ∀ i, D.primitiveWeight i = 1 := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
  have hconn : G.Connected := f.component_graph_connected b
  let : Nonempty ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := hconn.nonempty
  intro hdeg
  constructor
  · apply IntersectionMatrix.exists_spanning_cycle_of_degree_two G hconn
    intro i
    exact IntersectionMatrix.degree_two_of_degree_le_two G D.primitiveWeight
      (f.primitive_weight_balanced b hm hcard) (fun j ↦ D.primitiveWeight_pos j) hdeg i
  · intro i
    exact IntersectionMatrix.primitive_weights_one_of_degree_le_two G D.primitiveWeight
      (f.primitive_weight_balanced b hm hcard) (fun j ↦ D.primitiveWeight_pos j) hdeg hconn
      (IntersectionMatrix.gcd_primitive D.weight_pos) i

/-- In the cycle case the closed walk contains every component and every edge
of the component graph. -/
theorem component_graph_cycle_edges (hm : IsRelativelyMinimal E p)
    (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    (∀ i, G.degree i ≤ 2) →
      ∃ (i : _) (q : G.Walk i i), q.IsCycle ∧ (∀ j, j ∈ q.support) ∧
        ∀ j k, G.Adj j k ↔ q.toSubgraph.Adj j k := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  intro hdeg
  obtain ⟨⟨i,q,hcycle,hspan⟩,_⟩ := f.component_graph_cycle b hm hcard hdeg
  exact ⟨i,q,hcycle,hspan,IntersectionMatrix.cycle_spanning_edges_of_degree_le_two _
    (f.component_graph_connected b) hdeg q hcycle⟩

/-- In the four-branch case the primitive multiplicity is two at the center
and one at every neighboring component. -/
theorem component_graph_degree_four_primitive (hm : IsRelativelyMinimal E p)
    (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    G.degree i = 4 → D.primitiveWeight i = 2 ∧
      ∀ j, G.Adj i j → D.primitiveWeight j = 1 := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
  have hconn : G.Connected := f.component_graph_connected b
  let : Nonempty ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := hconn.nonempty
  exact IntersectionMatrix.degree_four_primitive_weights G D.primitiveWeight
    (f.primitive_weight_balanced b hm hcard) (fun j ↦ D.primitiveWeight_pos j) hconn
    (IntersectionMatrix.gcd_primitive D.weight_pos) i

/-- In the cycle case the actual component multiplicities all equal the
common fiber multiplicity. -/
theorem component_graph_cycle_weights (hm : IsRelativelyMinimal E p)
    (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    (∀ i, G.degree i ≤ 2) → ∀ i, D.weight i = D.multiplicity := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  intro hdeg i
  have hp := (f.component_graph_cycle b hm hcard hdeg).2 i
  rw [← D.multiplicity_mul_primitiveWeight i, hp, mul_one]

/-- In the four-branch case the actual multiplicities are twice the common
multiplicity at the center and once it at each leaf. -/
theorem component_graph_degree_four_weights (hm : IsRelativelyMinimal E p)
    (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    G.degree i = 4 → D.weight i = 2 * D.multiplicity ∧
      ∀ j, G.Adj i j → D.weight j = D.multiplicity := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  intro hdeg
  obtain ⟨hi, hj⟩ := f.component_graph_degree_four_primitive b hm hcard i hdeg
  constructor
  · rw [← D.multiplicity_mul_primitiveWeight i, hi, mul_comm]
  · intro j hadj
    rw [← D.multiplicity_mul_primitiveWeight j, hj j hadj, mul_one]

/-- A branching component has two distinct neighbors of strictly smaller
primitive multiplicity. -/
theorem component_graph_exists_two_lower (hm : IsRelativelyMinimal E p)
    (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    3 ≤ G.degree i → ∃ j k, j ≠ k ∧ G.Adj i j ∧ G.Adj i k ∧
      D.primitiveWeight j < D.primitiveWeight i ∧ D.primitiveWeight k < D.primitiveWeight i := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  exact IntersectionMatrix.exists_two_lower_neighbors _ D.primitiveWeight
    (f.primitive_weight_balanced b hm hcard) (fun j ↦ D.primitiveWeight_pos j) i

end ComplexGeometry.IsEllipticFibration
