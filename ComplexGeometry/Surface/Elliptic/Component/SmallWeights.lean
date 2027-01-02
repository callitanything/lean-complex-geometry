module

import ComplexGeometry.Surface.Elliptic.Component.IrreducibleFiber
import ComplexGeometry.Surface.Fibration.Primitive.IrreduciblePrimitive
import ComplexGeometry.Surface.Elliptic.Component.PairIntersection
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveConnected

/-! # Multiplicities for small elliptic fibers -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.IsEllipticFibration
open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)

omit [CompactSpace X] [T2Space X] in
/-- The sole component has primitive weight one and its actual weight is the
positive fiber multiplicity. -/
theorem sole_component_weights
    [Subsingleton ↥(divisorComponents (fiberDivisorSection f.holomorphic b))] :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    0 < D.multiplicity ∧ ∀ i, D.primitiveWeight i = 1 ∧ D.weight i = D.multiplicity := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  obtain ⟨x,hx⟩ := f.surjective b
  have hz : (fiberDivisorSection f.holomorphic b).val x = 0 := by
    have : x ∈ {y | (fiberDivisorSection f.holomorphic b).val y = 0} := by
      rw [fiberDivisor_support]; exact hx
    exact this
  refine ⟨D.multiplicity_pos ⟨x,hz⟩,?_⟩
  intro i
  have hi : IsIrreducibleAnalyticSubset E {y | (fiberDivisorSection f.holomorphic b).val y = 0} := by
    rw [fiberDivisor_support f.holomorphic b, ← f.sole_component_eq_fiber b i]
    exact i.property.1.1
  have hw := D.primitiveWeight_eq_one_of_irreducible hi i
  exact ⟨hw, by simpa [hw] using (D.multiplicity_mul_primitiveWeight i).symm⟩

/-- Two components have equal positive multiplicity and primitive weight one. -/
theorem two_components_weights (hm : IsRelativelyMinimal E p)
    (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) (hij : i ≠ j)
    (hcover : ∀ a, a = i ∨ a = j) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    0 < D.multiplicity ∧ ∀ a, D.primitiveWeight a = 1 ∧ D.weight a = D.multiplicity := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  have htwo := f.two_components_intersection_eq_two b hm i j hij hcover
  obtain ⟨_,hi,hj⟩ := f.component_intersection_eq_two b hm i j hij htwo
  have hw (a : _) : D.weight a = D.multiplicity := by
    rcases hcover a with rfl | rfl <;> assumption
  have hp : 0 < D.multiplicity := by rw [← hi]; exact D.weight_pos i
  refine ⟨hp,fun a ↦ ⟨?_,hw a⟩⟩
  apply Nat.eq_of_mul_eq_mul_left hp
  simpa [hw a] using D.multiplicity_mul_primitiveWeight a

/-- Three components have equal positive multiplicity and primitive weight one. -/
theorem three_components_weights (hm : IsRelativelyMinimal E p)
    (i j k : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcover : ∀ a, a = i ∨ a = j ∨ a = k) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    0 < D.multiplicity ∧ ∀ a, D.primitiveWeight a = 1 ∧ D.weight a = D.multiplicity := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  have hw := (f.three_components_form_triangle b hm i j k hij hik hjk hcover).1
  have hp : 0 < D.multiplicity := by rw [← hw i]; exact D.weight_pos i
  refine ⟨hp,fun a ↦ ⟨?_,hw a⟩⟩
  apply Nat.eq_of_mul_eq_mul_left hp
  simpa [hw a] using D.multiplicity_mul_primitiveWeight a

end ComplexGeometry.IsEllipticFibration
