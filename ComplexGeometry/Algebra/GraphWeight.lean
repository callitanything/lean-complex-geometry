module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# A lower bound on the sum of positive integral edge weights
-/

@[expose] public noncomputable section

open Function Set SimpleGraph

namespace ComplexGeometry

open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem adjacency_sum :
    (∑ u, ∑ v, if G.Adj u v then (1 : ℤ) else 0) = 2 * (Nat.card G.edgeSet : ℤ) := by
  have he (u : V) : (∑ v, if G.Adj u v then (1 : ℤ) else 0) = (G.degree u : ℤ) := by
    rw [← Finset.sum_filter,← neighborFinset_eq_filter]
    simp
  simp_rw [he]
  rw [← Nat.cast_sum,sum_degrees_eq_twice_card_edges,edgeFinset_card,Nat.card_eq_fintype_card]
  simp

variable (w : V → V → ℤ) (hn : ∀ u v, 0 ≤ w u v)
  (ha : ∀ u v, 0 < w u v ↔ G.Adj u v)

include hn ha

omit [Fintype V] in
theorem adjacency_le_weight (u v : V) :
    (if G.Adj u v then (1 : ℤ) else 0) ≤ w u v := by
  split
  · exact (ha u v).mpr ‹_›
  · exact hn u v

theorem twice_edges_le_weight_sum :
    2 * (Nat.card G.edgeSet : ℤ) ≤ ∑ u, ∑ v, w u v := by
  rw [← adjacency_sum]
  exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ adjacency_le_weight G w hn ha u v

theorem twice_edges_eq_weight_sum_iff :
    2 * (Nat.card G.edgeSet : ℤ) = ∑ u, ∑ v, w u v ↔ ∀ u v, w u v ≤ 1 := by
  rw [← adjacency_sum]
  have hl := adjacency_le_weight G w hn ha
  rw [Finset.sum_eq_sum_iff_of_le (fun u _ ↦ Finset.sum_le_sum (fun v _ ↦ hl u v))]
  constructor
  · intro he u v
    have hv := (Finset.sum_eq_sum_iff_of_le (fun a _ ↦ hl u a)).mp
      (he u (Finset.mem_univ u)) v (Finset.mem_univ v)
    rw [← hv]
    split <;> decide
  · intro hw u _
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h := hn u v
    have h' := hw u v
    rw [← ha]
    split <;> omega

end ComplexGeometry
