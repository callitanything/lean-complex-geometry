module

import ComplexGeometry.Algebra.IntersectionMatrix.BalancedArms
public import ComplexGeometry.Surface.Divisor.Connected.ConnectedCurveGraph
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Elliptic.Component.FiberGraph

/-! # Disjoint descending arms in elliptic fiber component graphs -/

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

/-- Every branching component has two disjoint descending arms ending at
distinct leaves, with degree two at every nonterminal arm component. -/
theorem component_graph_two_descending_arms (hm : IsRelativelyMinimal E p)
    (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    3 ≤ G.degree i →
    ∃ (a c z₁ z₂ : _) (p : G.Walk a z₁) (q : G.Walk c z₂),
      G.Adj i a ∧ G.Adj i c ∧ a ≠ c ∧ z₁ ≠ z₂ ∧
      p.IsPath ∧ q.IsPath ∧
      p.support.Pairwise (fun x y ↦ D.primitiveWeight y < D.primitiveWeight x) ∧
      q.support.Pairwise (fun x y ↦ D.primitiveWeight y < D.primitiveWeight x) ∧
      p.support.Disjoint q.support ∧
      (∀ t ∈ p.support, D.primitiveWeight t < D.primitiveWeight i) ∧
      (∀ t ∈ q.support, D.primitiveWeight t < D.primitiveWeight i) ∧
      (∀ t ∈ p.support, t ≠ z₁ → G.degree t = 2) ∧
      (∀ t ∈ q.support, t ≠ z₂ → G.degree t = 2) ∧
      G.degree z₁ = 1 ∧ G.degree z₂ = 1 := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  exact IntersectionMatrix.exists_two_disjoint_descending_arms _ D.primitiveWeight
    (f.primitive_weight_balanced b hm hcard) (fun j ↦ D.primitiveWeight_pos j) i

end ComplexGeometry.IsEllipticFibration
