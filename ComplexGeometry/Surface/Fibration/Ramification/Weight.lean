module

import ComplexGeometry.Surface.Elliptic.Vertical.ComponentEquations
public import ComplexGeometry.Surface.Elliptic.Vertical.PrimitiveExcess

/-!
# Repeated components of the full divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.IsCompactDivisor

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (D : IsCompactDivisor s)

/-- Multiplicity removed when differentiating a local defining function.
This uses the full divisor before dividing by any common factor. -/
def ramificationWeight (i : ↥(divisorComponents s)) : ℕ := D.weight i - 1

theorem ramificationWeight_succ (i : ↥(divisorComponents s)) :
    D.ramificationWeight i + 1 = D.weight i :=
  Nat.sub_add_cancel (D.weight_pos i)

variable [Fintype ↥(divisorComponents s)]

theorem ramificationWeight_eq (hm : 0 < D.multiplicity) (i : ↥(divisorComponents s)) :
    D.ramificationWeight i =
      D.primitiveWeight i * (D.multiplicity - 1) + D.primitiveExcess i := by
  have h := D.multiplicity_mul_primitiveWeight i
  rw [Nat.mul_sub, mul_one, mul_comm _ D.multiplicity, h]
  have hle : D.primitiveWeight i ≤ D.weight i :=
    (Nat.le_mul_of_pos_left _ hm).trans_eq h
  have hp := D.primitiveExcess_succ i
  have hw := D.ramificationWeight_succ i
  omega

abbrev ramificationLine := weightedTensor D.equations.line D.ramificationWeight

abbrev ramificationSection : D.ramificationLine.sections := D.weighted D.ramificationWeight

theorem ramification_coeff (hm : 0 < D.multiplicity) (x y : X) :
    D.ramificationLine.coeff D.ramificationSection.val (D.ramificationLine.indexAt x) y =
      D.primitiveLine.coeff D.primitiveSection.val (D.primitiveLine.indexAt x) y ^
        (D.multiplicity - 1) *
      D.excessLine.coeff D.excessSection.val (D.excessLine.indexAt x) y := by
  have he : D.ramificationLine.coeff D.ramificationSection.val
      (D.ramificationLine.indexAt x) y =
        ∏ i, D.componentEquation x i y ^ D.ramificationWeight i :=
    coeff_weightedTensor D.equations.line D.equations.sectionAt D.ramificationWeight _ _
  simp only [he, D.ramificationWeight_eq hm, pow_add, pow_mul, D.primitive_coeff,
    D.primitiveExcess_succ, D.excess_coeff, Finset.prod_mul_distrib, Finset.prod_pow]

end ComplexGeometry.LineCocycle.IsCompactDivisor
