module

import ComplexGeometry.Surface.Elliptic.Component.FiberArmCover
import ComplexGeometry.Surface.Elliptic.Component.ArmOrbifold
public import ComplexGeometry.Algebra.IntersectionMatrix.ArmCover
public import ComplexGeometry.Surface.Divisor.Connected.ConnectedCurveGraph
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Algebra.IntersectionMatrix.ArmLengths
import ComplexGeometry.Surface.Elliptic.Component.FiberGraph
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveConnected

/-! # Lengths and weights of three-arm elliptic fiber graphs -/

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

/-- The three descending arms of a degree-three component cover the graph,
have no cross edges, and have one of the three allowed length and weight patterns. -/
theorem component_graph_three_arm_lengths (hm : IsRelativelyMinimal E p)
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
      (∀ x ∈ B.path.support, ∀ y ∈ C.path.support, ¬G.Adj x y) ∧
      (([A.path.length + 2, B.path.length + 2, C.path.length + 2].Perm [2,3,6] ∧
          D.primitiveWeight i = 6) ∨
       ([A.path.length + 2, B.path.length + 2, C.path.length + 2].Perm [2,4,4] ∧
          D.primitiveWeight i = 4) ∨
       ([A.path.length + 2, B.path.length + 2, C.path.length + 2] = [3,3,3] ∧
          D.primitiveWeight i = 3)) := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
  let : Nonempty ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := ⟨i⟩
  intro hdeg hstrict
  obtain ⟨A,B,C,hab,hac,hbc,hAB,hAC,hBC,hcov,heAB,heAC,heBC⟩ :=
    f.component_graph_three_strict_arms b hm hcard i hdeg hstrict
  have hcases := IntersectionMatrix.three_arm_primitive_root_cases G D.primitiveWeight
    (f.primitive_weight_balanced b hm hcard) (fun j ↦ D.primitiveWeight_pos j)
    A B C hdeg hab hac hbc hcov (IntersectionMatrix.gcd_primitive D.weight_pos)
  exact ⟨A,B,C,hab,hac,hbc,hAB,hAC,hBC,hcov,heAB,heAC,heBC,hcases⟩

/-- The three-arm cases have respectively 9, 8 or 7 components and maximal
primitive multiplicity 6, 4 or 3. -/
theorem component_graph_three_arm_numerical_cases (hm : IsRelativelyMinimal E p)
    (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    G.degree i = 3 → (∀ j, G.Adj i j → D.primitiveWeight j < D.primitiveWeight i) →
    (∀ j, D.primitiveWeight j ≤ D.primitiveWeight i) ∧
    ((Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) = 9 ∧
        D.primitiveWeight i = 6) ∨
     (Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) = 8 ∧
        D.primitiveWeight i = 4) ∨
     (Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) = 7 ∧
        D.primitiveWeight i = 3)) := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
  let : Nonempty ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := ⟨i⟩
  intro hdeg hstrict
  obtain ⟨A,B,C,hab,hac,hbc,hAB,hAC,hBC,hcov,_,_,_,_⟩ :=
    f.component_graph_three_arm_lengths b hm hcard i hdeg hstrict
  constructor
  · exact IntersectionMatrix.three_arm_root_max G D.primitiveWeight A B C hcov
  · have hnum := IntersectionMatrix.three_arm_primitive_numerical_cases G D.primitiveWeight
      (f.primitive_weight_balanced b hm hcard) (fun j ↦ D.primitiveWeight_pos j)
      A B C hdeg hab hac hbc hAB hAC hBC hcov (IntersectionMatrix.gcd_primitive D.weight_pos)
    simpa [Nat.card_eq_fintype_card] using hnum

end ComplexGeometry.IsEllipticFibration
