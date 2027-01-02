module

import ComplexGeometry.Algebra.IntersectionMatrix.BalancedGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Degree bounds for positive balanced graphs -/

@[expose] public noncomputable section

open Function SimpleGraph
open scoped Classical

namespace ComplexGeometry.IntersectionMatrix

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ)
  (hbal : ∀ v, 2 * w v = ∑ u, if G.Adj v u then w u else 0)

include hbal in
theorem balance_sum_neighbors (v : V) :
    2 * w v = ∑ u ∈ G.neighborFinset v, w u := by
  classical
  rw [hbal v, ← Finset.sum_filter]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]

include hbal in
/-- Every vertex of a positive balanced graph has degree at most four. -/
theorem degree_le_four (hpos : ∀ v, 0 < w v) (v : V) : G.degree v ≤ 4 := by
  classical
  have hs := balance_sum_neighbors G w hbal v
  have hl : G.degree v * w v ≤ 2 * (∑ u ∈ G.neighborFinset v, w u) := by
    calc
      _ = ∑ _ ∈ G.neighborFinset v, w v := by simp [Finset.sum_const]
      _ ≤ ∑ u ∈ G.neighborFinset v, 2 * w u := by
        apply Finset.sum_le_sum
        intro u hu
        exact neighbor_weight_le_twice G w hbal ((G.mem_neighborFinset v u).mp hu).symm
      _ = _ := by rw [Finset.mul_sum]
  apply Nat.le_of_mul_le_mul_right _ (hpos v)
  calc
    G.degree v * w v ≤ 2 * (∑ u ∈ G.neighborFinset v, w u) := hl
    _ = 4 * w v := by rw [← hs]; simp only [← Nat.mul_assoc]

include hbal in
/-- A vertex of maximal weight has degree at least two and at most four. -/
theorem max_weight_degree_bounds (hpos : ∀ v, 0 < w v) (v : V)
    (hmax : ∀ u, w u ≤ w v) : 2 ≤ G.degree v ∧ G.degree v ≤ 4 := by
  classical
  refine ⟨?_, degree_le_four G w hbal hpos v⟩
  apply Nat.le_of_mul_le_mul_right _ (hpos v)
  rw [balance_sum_neighbors G w hbal v]
  calc
    _ ≤ ∑ _ ∈ G.neighborFinset v, w v := Finset.sum_le_sum (fun u _ ↦ hmax u)
    _ = _ := by simp [Finset.sum_const]

include hbal in
/-- A vertex of degree four is twice as heavy as each neighbor, and its neighbors are leaves. -/
theorem degree_four_neighbors_are_leaves (hpos : ∀ v, 0 < w v) (v : V)
    (hdegree : G.degree v = 4) {u : V} (hu : G.Adj v u) :
    w v = 2 * w u ∧ ∀ t, G.Adj u t → t = v := by
  classical
  have hs := balance_sum_neighbors G w hbal v
  have hle (t : V) (ht : t ∈ G.neighborFinset v) : w v ≤ 2 * w t :=
    neighbor_weight_le_twice G w hbal ((G.mem_neighborFinset v t).mp ht).symm
  have heq : (∑ _ ∈ G.neighborFinset v, w v) =
      ∑ t ∈ G.neighborFinset v, 2 * w t := by
    rw [← Finset.mul_sum, ← hs]
    simp [Finset.sum_const, hdegree, ← Nat.mul_assoc]
  have he : w v = 2 * w u :=
    (Finset.sum_eq_sum_iff_of_le hle).mp heq u ((G.mem_neighborFinset v u).mpr hu)
  exact ⟨he, (twice_eq_neighbor_iff_leaf G w hbal hpos hu.symm).mp he.symm⟩

include hbal in
/-- A connected positive balanced graph with a vertex of degree four is a star. -/
theorem degree_four_graph_is_star (hpos : ∀ v, 0 < w v) (hc : G.Connected)
    (v : V) (hdegree : G.degree v = 4) :
    ∀ t, t = v ∨ G.Adj v t := by
  intro t
  have hr := (SimpleGraph.reachable_iff_reflTransGen v t).mp (hc.preconnected v t)
  induction hr with
  | refl => exact .inl rfl
  | tail hpath hedge ih =>
    rcases ih with h | h
    · exact .inr (h ▸ hedge)
    · exact .inl ((degree_four_neighbors_are_leaves G w hbal hpos v hdegree h).2 _ hedge)

end ComplexGeometry.IntersectionMatrix
