module

public import ComplexGeometry.Manifold.Canonical.Ring.Truncation
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The degree of a box of products in the canonical ring
-/

public section

open Function Polynomial Module Algebra
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

variable {I : Type*} [Fintype I] (x : I → canonicalRing E M) (n : ℕ)

theorem natDegree_canonical_product_le (m : I → Fin n) :
    (∏ i, x i ^ (m i : ℕ) : canonicalRing E M).val.natDegree ≤
      n * ∑ i, (x i).val.natDegree := by
  change ((canonicalRing E M).val (∏ i, x i ^ (m i : ℕ))).natDegree ≤ _
  rw [map_prod]
  simp only [map_pow]
  calc
    _ ≤ ∑ i, ((x i).val ^ (m i : ℕ)).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ i, n * (x i).val.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      exact natDegree_pow_le.trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (m i).isLt))
    _ = _ := (Finset.mul_sum _ _ _).symm

variable [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M]

theorem card_le_finrank_canonicalTruncation {N : ℕ}
    (hx : LinearIndependent ℂ x) (hd : ∀ i, (x i).val.natDegree ≤ N) :
    Fintype.card I ≤ finrank ℂ (canonicalTruncation E M N) := by
  let y : I → canonicalTruncation E M N := fun i ↦ ⟨x i, hd i⟩
  let : Module.Finite ℂ (canonicalTruncation E M N) := moduleFinite_canonicalTruncation E M N
  have hy : LinearIndependent ℂ y := by
    apply LinearIndependent.of_comp (canonicalTruncation E M N).subtype
    exact hx
  exact hy.fintype_card_le_finrank

theorem finrank_canonicalTruncation_le_of_plurigenus (N d C : ℕ)
    (h : ∀ m : ℕ, plurigenus E M m ≤ C * (m + 1) ^ d) :
    finrank ℂ (canonicalTruncation E M N) ≤ C * (N + 1) ^ (d + 1) := by
  calc
    _ ≤ ∑ i : Fin (N + 1), plurigenus E M i := finrank_canonicalTruncation_le E M N
    _ ≤ ∑ _i : Fin (N + 1), C * (N + 1) ^ d := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i.val + 1 ≤ N + 1 := by have := i.isLt; omega
      exact (h i).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hi' d))
    _ = C * (N + 1) ^ (d + 1) := by
      simp [pow_succ, mul_comm, mul_left_comm]

end ComplexGeometry
