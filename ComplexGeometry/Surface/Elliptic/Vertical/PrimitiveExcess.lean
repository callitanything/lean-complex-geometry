module

public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
import ComplexGeometry.Surface.Divisor.Component.WeightedDegree

/-!
# Divisorial excess of a primitive equation
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.IsCompactDivisor

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (D : IsCompactDivisor s) [Fintype ↥(divisorComponents s)]

/-- The coefficient left after removing one copy of each reduced component
from the primitive divisor. -/
def primitiveExcess (i : ↥(divisorComponents s)) : ℕ := D.primitiveWeight i - 1

theorem primitiveExcess_succ (i : ↥(divisorComponents s)) :
    D.primitiveExcess i + 1 = D.primitiveWeight i :=
  Nat.sub_add_cancel (D.primitiveWeight_pos i)

abbrev excessLine := weightedTensor D.equations.line D.primitiveExcess

abbrev excessSection : D.excessLine.sections := D.weighted D.primitiveExcess

theorem compact_excessSection : IsCompactDivisor D.excessSection :=
  D.weightedDivisor _

theorem excess_subset : {x | D.excessSection.val x = 0} ⊆ {x | s.val x = 0} :=
  D.weighted_subset _

theorem excessSection_ne_zero_of_proportional {k : ℤ}
    (h : ∀ i, (D.primitiveExcess i : ℤ) = k * (D.primitiveWeight i : ℤ))
    (x : X) : D.excessSection.val x ≠ 0 := by
  intro hx
  obtain ⟨i,hi,_⟩ := (D.weighted_zero_iff D.primitiveExcess).mp hx
  have hp : 0 < k := by
    by_contra! hn
    have := (h i).trans_le (mul_nonpos_of_nonpos_of_nonneg hn (by positivity))
    omega
  have hl := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega)
    (show (0 : ℤ) ≤ D.primitiveWeight i by positivity)
  rw [one_mul,← h i] at hl
  have he := D.primitiveExcess_succ i
  omega

end ComplexGeometry.LineCocycle.IsCompactDivisor
