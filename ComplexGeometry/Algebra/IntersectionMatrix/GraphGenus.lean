module

import ComplexGeometry.Algebra.IntersectionMatrix.GraphWeight
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The genus-zero criterion for a connected graph with positive integral weights
-/

@[expose] public noncomputable section

open Function Set SimpleGraph

namespace ComplexGeometry

open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

variable (w : V → V → ℤ) (g : V → ℤ) (n : ℤ)

theorem genus_formula_graph (hc : G.Connected)
    (hn : ∀ u v, 0 ≤ w u v) (ha : ∀ u v, 0 < w u v ↔ G.Adj u v)
    (hg : ∀ u, 0 ≤ g u)
    (he : 2 * n = 2 + (∑ u, (2 * g u - 2)) + ∑ u, ∑ v, w u v) :
    (∑ u, g u) + (Nat.card G.edgeSet : ℤ) + 1 - (Nat.card V : ℤ) ≤ n ∧
      0 ≤ n ∧ (n = 0 ↔ G.IsTree ∧ (∀ u, g u = 0) ∧ ∀ u v, w u v ≤ 1) := by
  have hcard := hc.card_vert_le_card_edgeSet_add_one
  have hb := twice_edges_le_weight_sum G w hn ha
  have hs : 0 ≤ ∑ u, g u := Finset.sum_nonneg fun u _ ↦ hg u
  have hz : (∑ u, g u) = 0 ↔ ∀ u, g u = 0 := by
    simpa using Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun u _ ↦ hg u)
  have ht := twice_edges_eq_weight_sum_iff G w hn ha
  have hV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at he
  refine ⟨by omega,by omega,?_⟩
  rw [isTree_iff_connected_and_card,and_iff_right hc,← hz,← ht]
  omega

end ComplexGeometry
