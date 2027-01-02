module

import ComplexGeometry.Surface.Elliptic.Component.FiberGraph
import ComplexGeometry.Algebra.IntersectionMatrix.EqualCard
public import ComplexGeometry.Surface.Divisor.Connected.ConnectedCurveGraph
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality

/-! # Equal-weight branch graphs of elliptic fibers -/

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

/-- A branching component with an equal-weight neighbor has a weight-two
backbone, two weight-one leaves at each endpoint, and no other components
or edges. The number of components is the backbone length plus five. -/
theorem component_graph_equal_branch_shape (hm : IsRelativelyMinimal E p)
    (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    let s := {v | D.primitiveWeight v = D.primitiveWeight i}
    let H := G.induce s
    let r : s := ⟨i,rfl⟩
    3 ≤ G.degree i → (∃ j, G.Adj i j ∧ D.primitiveWeight j = D.primitiveWeight i) →
    D.primitiveWeight i = 2 ∧ ∃ (z : s) (q : H.Walk r z), q.IsPath ∧ r ≠ z ∧
      (∀ x, x ∈ q.support) ∧ (∀ x y, H.Adj x y ↔ q.toSubgraph.Adj x y) ∧
      (∀ v : s, G.degree v.val = 3 ↔ v = r ∨ v = z) ∧
      (∀ x, (D.primitiveWeight x = 2) ∨ (D.primitiveWeight x = 1 ∧ ∃ y, G.Adj x y ∧
        (y = i ∨ y = z.val) ∧ ∀ t, G.Adj x t → t = y)) ∧
      (∀ v : s, (v = r ∨ v = z) →
        ∃ a c d, a ≠ c ∧ a ≠ d ∧ c ≠ d ∧
          G.Adj v.val a ∧ G.Adj v.val c ∧ G.Adj v.val d ∧
          D.primitiveWeight a = 2 ∧ D.primitiveWeight c = 1 ∧ D.primitiveWeight d = 1 ∧
          (∀ t, G.Adj c t → t = v.val) ∧ (∀ t, G.Adj d t → t = v.val) ∧
          ∀ t, G.Adj v.val t → t = a ∨ t = c ∨ t = d) ∧
      Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) = q.length + 5 := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
  let : Nonempty ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := ⟨i⟩
  intro hdeg ⟨j,hij,he⟩
  obtain ⟨hroot,z,q,hpath,hne,hspan,hedges,hbranch,hweights,hends,hcount⟩ :=
    IntersectionMatrix.equal_edge_primitive_card G D.primitiveWeight
      (f.primitive_weight_balanced b hm hcard) (fun k ↦ D.primitiveWeight_pos k)
      (f.component_graph_connected b) hij he hdeg (IntersectionMatrix.gcd_primitive D.weight_pos)
  refine ⟨hroot,z,q,hpath,hne,hspan,hedges,hbranch,hweights,hends,?_⟩
  simpa [Nat.card_eq_fintype_card] using hcount

end ComplexGeometry.IsEllipticFibration
