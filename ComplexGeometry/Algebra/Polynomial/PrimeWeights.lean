module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Simultaneous weights in a unique factorization domain

The first element determines the support. The exponent of the second
element is allowed to vanish at some of the primes. Only finitely many
indices are used, even when the ambient monoid lives in a higher universe.
-/

public section

open Finset

namespace ComplexGeometry

variable {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]

/-- Simultaneous prime factorizations when the second support is contained in the first. -/
theorem exists_common_prime_weights {T u : R} (hT : T ≠ 0) (hu : u ≠ 0)
    (hs : ∀ p : R, Prime p → p ∣ u → p ∣ T) :
    ∃ (n : ℕ) (p : Fin n → R) (m a : Fin n → ℕ),
      (∀ i, Prime (p i)) ∧ Pairwise (fun i j ↦ IsRelPrime (p i) (p j)) ∧
      (∀ i, 0 < m i) ∧ Associated (∏ i, p i ^ m i) T ∧
        Associated (∏ i, p i ^ a i) u := by
  classical
  let : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let S := (UniqueFactorizationMonoid.normalizedFactors T).toFinset
  let U := (UniqueFactorizationMonoid.normalizedFactors u).toFinset
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let p : Fin (Fintype.card S) → R := fun i ↦ (e i : R)
  let m : Fin (Fintype.card S) → ℕ := fun i ↦ (UniqueFactorizationMonoid.normalizedFactors T).count (p i)
  let a : Fin (Fintype.card S) → ℕ := fun i ↦ (UniqueFactorizationMonoid.normalizedFactors u).count (p i)
  have hp (i : Fin (Fintype.card S)) : p i ∈ UniqueFactorizationMonoid.normalizedFactors T := by
    exact Multiset.mem_toFinset.mp (e i).property
  have hsub : U ⊆ S := by
    intro q hq
    have hqu : q ∈ UniqueFactorizationMonoid.normalizedFactors u := Multiset.mem_toFinset.mp hq
    apply Multiset.mem_toFinset.mpr
    apply (UniqueFactorizationMonoid.mem_normalizedFactors_iff' hT).mpr
    exact ⟨UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqu,
      UniqueFactorizationMonoid.normalize_normalized_factor q hqu,
      hs q (UniqueFactorizationMonoid.prime_of_normalized_factor q hqu)
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hqu)⟩
  refine ⟨Fintype.card S, p, m, a, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i ↦ UniqueFactorizationMonoid.prime_of_normalized_factor (p i) (hp i)
  · intro i j hij
    apply (UniqueFactorizationMonoid.prime_of_normalized_factor (p i) (hp i)).irreducible.isRelPrime_iff_not_dvd.mpr
    intro h
    have heq : p i = p j := UniqueFactorizationMonoid.normalizedFactors_eq_of_dvd T
      (p i) (hp i) (p j) (hp j) h
    apply hij
    exact e.injective (Subtype.ext heq)
  · intro i
    exact Multiset.count_pos.mpr (hp i)
  · have hprod : (∏ i, p i ^ m i) = (UniqueFactorizationMonoid.normalizedFactors T).prod := by
      calc
        (∏ i, p i ^ m i) = ∏ q : S, (q : R) ^ (UniqueFactorizationMonoid.normalizedFactors T).count (q : R) := by
          apply Fintype.prod_equiv e
          intro i
          rfl
        _ = ∏ q ∈ S, q ^ (UniqueFactorizationMonoid.normalizedFactors T).count q :=
          Finset.prod_coe_sort S (fun q : R ↦ q ^ (UniqueFactorizationMonoid.normalizedFactors T).count q)
        _ = (UniqueFactorizationMonoid.normalizedFactors T).prod := by
          simpa [S] using (Finset.prod_multiset_map_count (UniqueFactorizationMonoid.normalizedFactors T) id).symm
    rw [hprod]
    exact UniqueFactorizationMonoid.prod_normalizedFactors hT
  · have hprod : (∏ i, p i ^ a i) = (UniqueFactorizationMonoid.normalizedFactors u).prod := by
      calc
        (∏ i, p i ^ a i) = ∏ q : S, (q : R) ^ (UniqueFactorizationMonoid.normalizedFactors u).count (q : R) := by
          apply Fintype.prod_equiv e
          intro i
          rfl
        _ = ∏ q ∈ S, q ^ (UniqueFactorizationMonoid.normalizedFactors u).count q :=
          Finset.prod_coe_sort S (fun q : R ↦ q ^ (UniqueFactorizationMonoid.normalizedFactors u).count q)
        _ = ∏ q ∈ U, q ^ (UniqueFactorizationMonoid.normalizedFactors u).count q := by
          symm
          apply Finset.prod_subset hsub
          intro q hq hqu
          have hz : (UniqueFactorizationMonoid.normalizedFactors u).count q = 0 :=
            Multiset.count_eq_zero.mpr (by simpa [U] using hqu)
          simp [hz]
        _ = (UniqueFactorizationMonoid.normalizedFactors u).prod := by
          simpa [U] using (Finset.prod_multiset_map_count (UniqueFactorizationMonoid.normalizedFactors u) id).symm
    rw [hprod]
    exact UniqueFactorizationMonoid.prod_normalizedFactors hu

end ComplexGeometry
