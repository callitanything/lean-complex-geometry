module

public import ComplexGeometry.Algebra.IntersectionMatrix.ArmCover
public import ComplexGeometry.Surface.Divisor.Connected.ConnectedCurveGraph
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Elliptic.Component.FiberGraph

/-! # Three-arm component graphs of elliptic fibers -/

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

/-- If a degree-three component has only lighter neighbors, its graph is
covered by three disjoint descending arms with no edges between them. -/
theorem component_graph_three_strict_arms (hm : IsRelativelyMinimal E p)
    (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    G.degree i = 3 → (∀ j, G.Adj i j → D.primitiveWeight j < D.primitiveWeight i) →
    ∃ A B C : IntersectionMatrix.DescendingArm G D.primitiveWeight i,
      A.start ≠ B.start ∧ A.start ≠ C.start ∧ B.start ≠ C.start ∧
      A.path.support.Disjoint B.path.support ∧ A.path.support.Disjoint C.path.support ∧
      B.path.support.Disjoint C.path.support ∧
      (∀ t, t = i ∨ t ∈ A.path.support ∨ t ∈ B.path.support ∨ t ∈ C.path.support) ∧
      (∀ x ∈ A.path.support, ∀ y ∈ B.path.support, ¬G.Adj x y) ∧
      (∀ x ∈ A.path.support, ∀ y ∈ C.path.support, ¬G.Adj x y) ∧
      (∀ x ∈ B.path.support, ∀ y ∈ C.path.support, ¬G.Adj x y) := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  exact IntersectionMatrix.three_strict_arms_cover _ D.primitiveWeight
    (f.primitive_weight_balanced b hm hcard) (f.component_graph_connected b) i

end ComplexGeometry.IsEllipticFibration
