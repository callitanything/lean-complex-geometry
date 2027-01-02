module

public import ComplexGeometry.Surface.Elliptic.Component.FiberLargeClassification
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
public import ComplexGeometry.Surface.Elliptic.Component.FiberArmClassification
public import ComplexGeometry.Surface.Elliptic.Component.FiberEqualBranch

/-! # Numerical alternatives for reducible elliptic fiber graphs -/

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

/-- For a relatively minimal fiber with at least four components, the
component count and maximum primitive weight have one of the Kodaira graph
patterns. -/
theorem component_graph_primitive_cases (hm : IsRelativelyMinimal E p)
    (hcard : 4 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    (∀ i, D.primitiveWeight i = 1) ∨
    (∃ i, D.primitiveWeight i = 2 ∧ (∀ j, D.primitiveWeight j ≤ 2) ∧
      5 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) ∨
    (Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) = 7 ∧
      ∃ i, D.primitiveWeight i = 3 ∧ ∀ j, D.primitiveWeight j ≤ 3) ∨
    (Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) = 8 ∧
      ∃ i, D.primitiveWeight i = 4 ∧ ∀ j, D.primitiveWeight j ≤ 4) ∨
    (Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) = 9 ∧
      ∃ i, D.primitiveWeight i = 6 ∧ ∀ j, D.primitiveWeight j ≤ 6) := by
  dsimp only
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
  obtain ⟨kind,⟨hshape,_,_,_,_⟩,_⟩ := f.component_graph_large_classification b hm hcard
  obtain ⟨hc,⟨i,hi⟩,hmax,hdata⟩ := hshape
  cases kind with
  | cycle n =>
    left
    change 4 ≤ n ∧ IntersectionMatrix.CycleGraphData G D.primitiveWeight at hdata
    exact hdata.2.1
  | star n =>
    right; left
    have hc' : Fintype.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) = n + 5 := hc
    refine ⟨i,hi,hmax,?_⟩
    simpa [Nat.card_eq_fintype_card] using (show 5 ≤ Fintype.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) by omega)
  | ivStar =>
    right; right; left
    exact ⟨by simpa [Nat.card_eq_fintype_card, IntersectionMatrix.LargeGraphKind.componentCount] using hc,i,hi,hmax⟩
  | iiiStar =>
    right; right; right; left
    exact ⟨by simpa [Nat.card_eq_fintype_card, IntersectionMatrix.LargeGraphKind.componentCount] using hc,i,hi,hmax⟩
  | iiStar =>
    right; right; right; right
    exact ⟨by simpa [Nat.card_eq_fintype_card, IntersectionMatrix.LargeGraphKind.componentCount] using hc,i,hi,hmax⟩

end ComplexGeometry.IsEllipticFibration
