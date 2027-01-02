module

import ComplexGeometry.Manifold.Canonical.Growth.HomogeneousGenerators
import ComplexGeometry.Manifold.Canonical.Growth.Products
import ComplexGeometry.Algebra.Polynomial.HomogeneousBox
import ComplexGeometry.Manifold.Canonical.Growth.DimensionShift
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
import ComplexGeometry.Algebra.Polynomial.MonomialTest

/-!
# A lower estimate for the plurigenera on one progression
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped ENat

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M]

/-- Independent terms in one degree give a box of independent monomials
in each sufficiently large multiple of that degree. -/
theorem plurigenus_lower_of_independent_terms {d k : ℕ}
    (s : Fin (k + 1) → canonicalPower E M (d : ℤ))
    (hi : AlgebraicIndependent ℂ (fun i ↦ canonicalTerm d (s i)))
    (n D : ℕ) (hD : k * n ≤ D) : (n + 1) ^ k ≤ plurigenus E M (d * D) := by
  obtain ⟨u, hu, he⟩ := exists_homogeneous_box k n D hD
  have h := card_le_plurigenus_of_products s u (D := d * D)
    (fun j ↦ by rw [he]) ((algebraicIndependent_iff_independent_products.mp hi).comp u hu)
  simpa [Fintype.card_fun] using h

variable [ConnectedSpace M]

/-- For every lower bound `k` on the Kodaira dimension, there is a
single positive step on whose multiples the lower growth estimate holds. -/
theorem exists_plurigenus_lower_multiples {k : ℕ}
    (hk : (k : WithBot ℕ∞) ≤ kodairaDimension E M) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, (n + 1) ^ k ≤ plurigenus E M (d * n) := by
  obtain ⟨d, hd, s, hi⟩ :=
    exists_independent_canonicalTerms E M ((nat_le_kodairaDimension_iff_trdeg E M k).mp hk)
  refine ⟨d * (k + 1), by positivity, fun n ↦ ?_⟩
  rw [mul_assoc]
  exact plurigenus_lower_of_independent_terms E M s hi n _
    (Nat.mul_le_mul_right n (Nat.le_succ k))

end ComplexGeometry
