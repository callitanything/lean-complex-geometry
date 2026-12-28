module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Parts of two products selected by a pair of multiplicities

A reduced factor may split into several primes. Marking the factor by
the two exponents is invariant under such splitting. This also allows a
unit to appear after a change of the base point.
-/

@[expose] public section

open Finset

namespace ComplexGeometry

variable {R J : Type*} [CommMonoidWithZero R] [Fintype J]

/-- Product of all the factors carrying the specified pair of exponents. -/
def markedProduct (s : J → R) (m a : J → ℕ) (w : ℕ × ℕ) : R :=
  ∏ i, if (m i, a i) = w then s i else 1

/-- A simultaneous factorization by pairwise relatively prime reduced elements. -/
structure IsReducedPair (T u : R) (s : J → R) (m a : J → ℕ) : Prop where
  first : Associated (∏ i, s i ^ m i) T
  second : Associated (∏ i, s i ^ a i) u
  positive : ∀ i, 0 < m i
  reduced : ∀ i, Squarefree (s i)
  separate : Pairwise (fun i j ↦ IsRelPrime (s i) (s j))

variable [UniqueFactorizationMonoid R] {T u : R} {s : J → R} {m a : J → ℕ}

theorem IsReducedPair.emultiplicity_eq (h : IsReducedPair T u s m a)
    {p : R} (hp : Prime p) {i : J} (hi : p ∣ s i) :
    emultiplicity p T = m i ∧ emultiplicity p u = a i := by
  classical
  have hmult : emultiplicity p (s i) = 1 := by
    apply le_antisymm
    · exact ((squarefree_iff_emultiplicity_le_one (s i)).mp (h.reduced i) p).resolve_right hp.not_isUnit
    · simpa using (le_emultiplicity_of_pow_dvd (k := 1) (by simpa using hi))
  have hother (j : J) (hji : j ≠ i) : ¬ p ∣ s j := by
    intro hj
    exact hp.not_isUnit (h.separate hji hj hi)
  have hprod (b : J → ℕ) : emultiplicity p (∏ j, s j ^ b j) = b i := by
    rw [Finset.emultiplicity_prod hp]
    simp_rw [emultiplicity_pow hp]
    rw [Finset.sum_eq_single i]
    · simp [hmult]
    · intro j hj hji
      simp [emultiplicity_eq_zero.mpr (hother j hji)]
    · simp
  constructor
  · rw [← emultiplicity_eq_of_associated_right h.first, hprod]
  · rw [← emultiplicity_eq_of_associated_right h.second, hprod]

theorem IsReducedPair.prime_dvd_markedProduct_iff (h : IsReducedPair T u s m a)
    {p : R} (hp : Prime p) {w : ℕ × ℕ} :
    p ∣ markedProduct s m a w ↔
      p ∣ T ∧ emultiplicity p T = w.1 ∧ emultiplicity p u = w.2 := by
  classical
  constructor
  · intro hdiv
    change p ∣ ∏ i, if (m i, a i) = w then s i else 1 at hdiv
    obtain ⟨i, _, hi⟩ := (hp.dvd_finsetProd_iff _).mp hdiv
    by_cases hw : (m i, a i) = w
    · simp only [ite_eq_left hw] at hi
      have he := h.emultiplicity_eq hp hi
      refine ⟨?_, ?_, ?_⟩
      · apply h.first.dvd_iff_dvd_right.mp
        exact dvd_trans (dvd_pow hi (Nat.ne_of_gt (h.positive i)))
          (Finset.dvd_prod_of_mem (fun j ↦ s j ^ m j) (Finset.mem_univ i))
      · simpa [← hw] using he.1
      · simpa [← hw] using he.2
    · simp only [ite_eq_right hw] at hi
      exact (hp.not_isUnit (isUnit_of_dvd_one hi)).elim
  · rintro ⟨ht, hm, ha⟩
    have ht' := h.first.dvd_iff_dvd_right.mpr ht
    obtain ⟨i, _, hi⟩ := (hp.dvd_finsetProd_iff _).mp ht'
    have hi' : p ∣ s i := hp.dvd_of_dvd_pow hi
    have he := h.emultiplicity_eq hp hi'
    have hw : (m i, a i) = w := Prod.ext (by simpa [he.1] using hm) (by simpa [he.2] using ha)
    change p ∣ ∏ i, if (m i, a i) = w then s i else 1
    exact dvd_trans (by simpa [hw] using hi')
      (Finset.dvd_prod_of_mem (fun i ↦ if (m i, a i) = w then s i else 1) (Finset.mem_univ i))

theorem IsReducedPair.squarefree_markedProduct (h : IsReducedPair T u s m a)
    (w : ℕ × ℕ) : Squarefree (markedProduct s m a w) := by
  classical
  unfold markedProduct
  rw [← Finset.prod_filter]
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i hi j hj hij
    exact h.separate hij
  · intro i hi
    exact h.reduced i

theorem IsReducedPair.associated_markedProduct {K : Type*} [Fintype K] {T' u' : R}
    {s' : K → R} {m' a' : K → ℕ}
    (h : IsReducedPair T u s m a) (h' : IsReducedPair T' u' s' m' a')
    (hT : Associated T T') (hu : Associated u u') (w : ℕ × ℕ) :
    Associated (markedProduct s m a w) (markedProduct s' m' a' w) := by
  classical
  nontriviality R
  have hs := h.squarefree_markedProduct w
  have hs' := h'.squarefree_markedProduct w
  have hmult (p : R) (hp : Prime p) :
      emultiplicity p (markedProduct s m a w) =
        emultiplicity p (markedProduct s' m' a' w) := by
    have hdiv : p ∣ markedProduct s m a w ↔ p ∣ markedProduct s' m' a' w := by
      rw [h.prime_dvd_markedProduct_iff hp, h'.prime_dvd_markedProduct_iff hp]
      rw [← hT.dvd_iff_dvd_right, ← emultiplicity_eq_of_associated_right hT,
        ← emultiplicity_eq_of_associated_right hu]
    have hone (z : R) (hz : Squarefree z) (hd : p ∣ z) : emultiplicity p z = 1 := by
      apply le_antisymm
      · exact ((squarefree_iff_emultiplicity_le_one z).mp hz p).resolve_right hp.not_isUnit
      · simpa using (le_emultiplicity_of_pow_dvd (k := 1) (by simpa using hd))
    by_cases hd : p ∣ markedProduct s m a w
    · rw [hone _ hs hd, hone _ hs' (hdiv.mp hd)]
    · rw [emultiplicity_eq_zero.mpr hd, emultiplicity_eq_zero.mpr (mt hdiv.mpr hd)]
  apply associated_of_dvd_dvd
  · apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hs.ne_zero).mpr
    intro p hp
    exact (hmult p hp).le
  · apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hs'.ne_zero).mpr
    intro p hp
    exact (hmult p hp).ge

end ComplexGeometry
