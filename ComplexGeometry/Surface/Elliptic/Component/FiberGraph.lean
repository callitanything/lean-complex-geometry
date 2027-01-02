module

import ComplexGeometry.Surface.Elliptic.Component.PairIntersection
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
public import ComplexGeometry.Surface.Fibration.Intersection.ComponentMatrix
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Algebra.IntersectionMatrix.PrimitiveIntersections
import ComplexGeometry.Surface.Divisor.Connected.SupportConnected
import ComplexGeometry.Surface.Fibration.Intersection.ComponentKernel
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveConnected

/-! # The balanced graph equation for a reducible elliptic fiber -/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold Matrix
open scoped ContDiff Manifold Topology Classical

namespace ComplexGeometry.IsEllipticFibration

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)

omit [CompactSpace X] [T2Space X] in
/-- The component graph of an elliptic fiber is connected. -/
theorem component_graph_connected :
    (curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}).Connected := by
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  apply D.connected_graph_iff.mpr
  rw [fiberDivisor_support]
  exact f.connected b

/-- With at least three components, off-diagonal entries of the component
matrix are the adjacency entries of the simple graph. -/
theorem componentMatrix_eq_adjacency (hm : IsRelativelyMinimal E p)
    (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) (hij : i ≠ j) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    D.componentMatrix f.dimension i j =
      if (curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}).Adj i j
      then 1 else 0 := by
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  have hc : 3 ≤ Fintype.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := by
    simpa [Nat.card_eq_fintype_card] using hcard
  have hne : D.componentMatrix f.dimension i j ≠ 2 := by
    intro he
    have hall := (f.component_intersection_eq_two b hm i j hij he).1
    have hsub : (Finset.univ : Finset ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) ⊆ {i,j} := by
      intro k _
      simp only [Finset.mem_insert,Finset.mem_singleton]
      exact hall k
    have hle : Fintype.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) ≤ 2 := by
      simpa using (Finset.card_le_card hsub).trans (Finset.card_le_two (a := i) (b := j))
    omega
  have hn := D.componentMatrix_nonneg f.dimension i j hij
  have hu := f.component_intersection_le_two b hm i j hij
  have hadj : (curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}).Adj i j ↔
      0 < D.componentMatrix f.dimension i j := by
    change (i ≠ j ∧ (i.val ∩ j.val).Nonempty) ↔ _
    rw [D.componentMatrix_pos_iff f.dimension i j hij]
    exact ⟨And.right,fun h ↦ ⟨hij,h⟩⟩
  split_ifs with h
  · have h' := hadj.mp h
    omega
  · have h' : ¬ 0 < D.componentMatrix f.dimension i j := fun hp ↦ h (hadj.mpr hp)
    omega

/-- Primitive multiplicities satisfy the balanced neighbor equation on
the component graph as soon as there are at least three components. -/
theorem primitive_weight_balanced (hm : IsRelativelyMinimal E p)
    (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    ∀ i, 2 * D.primitiveWeight i =
      ∑ j, if (curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}).Adj i j
        then D.primitiveWeight j else 0 := by
  dsimp only
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  have hc : 3 ≤ Fintype.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := by
    simpa [Nat.card_eq_fintype_card] using hcard
  let : Nontrivial ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  intro i
  have hdiag := (f.component_of_reducible b hm i).1
  have hprim := IntersectionMatrix.primitive_mulVec D.weight_pos
    (D.componentMatrix_mul_weight f.dimension (D.component_degree_fiber f.holomorphic b f.dimension))
  have hrow := congrFun hprim i
  change (∑ j, D.componentMatrix f.dimension i j * (D.primitiveWeight j : ℤ)) = 0 at hrow
  have he (j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
      D.componentMatrix f.dimension i j * (D.primitiveWeight j : ℤ) =
        (if j = i then -2 * (D.primitiveWeight i : ℤ) else 0) +
        (if (curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}).Adj i j
          then (D.primitiveWeight j : ℤ) else 0) := by
    by_cases hji : j = i
    · subst j
      simp [hdiag]
    · have hq := f.componentMatrix_eq_adjacency b hm hcard i j (Ne.symm hji)
      rw [hq]
      split_ifs <;> simp
  simp_rw [he] at hrow
  rw [Finset.sum_add_distrib] at hrow
  have hI : 2 * (D.primitiveWeight i : ℤ) =
      ∑ j, if (curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}).Adj i j
        then (D.primitiveWeight j : ℤ) else 0 := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hrow
    linarith only [hrow]
  exact_mod_cast hI

end ComplexGeometry.IsEllipticFibration
