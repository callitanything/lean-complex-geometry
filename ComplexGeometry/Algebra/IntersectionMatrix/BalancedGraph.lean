module

public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Local inequalities for positive balanced graph weights

A positive weight is balanced when twice the weight at a vertex is the sum of
the weights of its neighbors.
-/

@[expose] public noncomputable section

open Function SimpleGraph
open scoped Classical

namespace ComplexGeometry.IntersectionMatrix

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ)
  (hbal : ∀ v, 2 * w v = ∑ u, if G.Adj v u then w u else 0)

include hbal

theorem neighbor_weight_le_twice {v u : V} (h : G.Adj v u) :
    w u ≤ 2 * w v := by
  rw [hbal v]
  simpa [h] using (Finset.single_le_sum
    (f := fun t ↦ if G.Adj v t then w t else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u))

theorem two_neighbor_weights_le_twice {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    w a + w b ≤ 2 * w v := by
  rw [hbal v]
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun t ↦ if G.Adj v t then w t else 0)
    (Finset.subset_univ ({a,b} : Finset V)) (fun _ _ _ ↦ Nat.zero_le _)
  simpa [ha,hb,hab] using h

theorem three_neighbor_weights_le_twice {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    w a + w b + w c ≤ 2 * w v := by
  rw [hbal v]
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun t ↦ if G.Adj v t then w t else 0)
    (Finset.subset_univ ({a,b,c} : Finset V)) (fun _ _ _ ↦ Nat.zero_le _)
  simpa [ha,hb,hc,hab,hac,hbc,add_assoc] using h

/-- Equality along an edge characterizes a leaf when all weights are positive. -/
theorem twice_eq_neighbor_iff_leaf (hpos : ∀ t, 0 < w t)
    {v u : V} (hu : G.Adj v u) :
    2 * w v = w u ↔ ∀ t, G.Adj v t → t = u := by
  constructor
  · intro he t ht
    by_contra hne
    have h := two_neighbor_weights_le_twice G w hbal hu ht (Ne.symm hne)
    have hp := hpos t
    omega
  · intro hall
    rw [hbal v, Finset.sum_eq_single u]
    · simp [hu]
    · intro t _ hne
      by_cases ht : G.Adj v t
      · exact (hne (hall t ht)).elim
      · simp [ht]
    · intro h
      exact (h (Finset.mem_univ u)).elim

theorem lower_neighbor_of_heavier {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) (hheavy : w v < w a) :
    w b < w v := by
  have h := two_neighbor_weights_le_twice G w hbal ha hb hab
  omega

/-- A vertex with a heavier neighbor has at most one other neighbor. -/
theorem unique_other_neighbor_of_heavier {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hheavy : w v < w a) : False := by
  have h := three_neighbor_weights_le_twice G w hbal ha hb hc hab hac hbc
  have hb' := neighbor_weight_le_twice G w hbal hb.symm
  have hc' := neighbor_weight_le_twice G w hbal hc.symm
  omega

/-- Along an edge descending from a heavier vertex, a further neighbor
has the same drop and is the only other neighbor. -/
theorem two_neighbors_of_heavier_balance {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) (hheavy : w v < w a) :
    w a + w b = 2 * w v := by
  have hcover (t : V) (ht : G.Adj v t) : t = a ∨ t = b := by
    by_contra hn
    have hta : t ≠ a := fun he ↦ hn (.inl he)
    have htb : t ≠ b := fun he ↦ hn (.inr he)
    exact unique_other_neighbor_of_heavier G w hbal ha hb ht hab hta.symm htb.symm hheavy
  have hsum : (∑ t, if G.Adj v t then w t else 0) = w a + w b := by
    rw [← Finset.sum_subset (Finset.subset_univ ({a,b} : Finset V))]
    · simp [ha,hb,hab]
    · intro t _ ht
      by_cases hadj : G.Adj v t
      · rcases hcover t hadj with rfl | rfl <;> simp at ht
      · simp [hadj]
  exact hsum.symm.trans (hbal v).symm

end ComplexGeometry.IntersectionMatrix
