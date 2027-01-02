module

import ComplexGeometry.Algebra.IntersectionMatrix.BalancedDegree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import ComplexGeometry.Algebra.IntersectionMatrix.BalancedGraph
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-! # Cycles and branch constraints for positive balanced graphs -/

@[expose] public noncomputable section

open Function SimpleGraph
open scoped Classical
namespace ComplexGeometry.IntersectionMatrix

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ)
  (hbal : ∀ v, 2 * w v = ∑ u, if G.Adj v u then w u else 0)

include hbal in
theorem degree_two_of_degree_le_two (hpos : ∀ v, 0 < w v)
    (hdegree : ∀ v, G.degree v ≤ 2) (v : V) : G.degree v = 2 := by
  classical
  have htotal : (∑ t, G.degree t * w t) = ∑ t, 2 * w t := by
    calc
      _ = ∑ t, ∑ u, if G.Adj t u then w t else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        rw [← Finset.sum_filter]
        have hset : Finset.univ.filter (G.Adj t) = G.neighborFinset t := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
        rw [hset]
        simp [Finset.sum_const]
      _ = ∑ u, ∑ t, if G.Adj u t then w t else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro t _
        rw [adj_comm]
      _ = _ := by simp_rw [← hbal]
  have hmul (t : V) : G.degree t * w t = 2 * w t :=
    (Finset.sum_eq_sum_iff_of_le (fun t _ ↦ Nat.mul_le_mul_right (w t) (hdegree t))).mp
      htotal t (Finset.mem_univ t)
  apply Nat.le_antisymm (hdegree v)
  apply Nat.le_of_mul_le_mul_right _ (hpos v)
  exact (hmul v).symm.le

include hbal in
/-- Positive balanced weights on a connected graph of degree at most two
are constant. -/
theorem weights_equal_of_degree_le_two (hpos : ∀ v, 0 < w v)
    (hdegree : ∀ v, G.degree v ≤ 2) (hc : G.Connected) (a b : V) : w a = w b := by
  classical
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ w ⟨a, Finset.mem_univ a⟩
  have hmax (t : V) : w t ≤ w m := hm t (Finset.mem_univ t)
  have hregular (t : V) : G.degree t = 2 :=
    degree_two_of_degree_le_two G w hbal hpos hdegree t
  have hstep (t u : V) (ht : w t = w m) (htu : G.Adj t u) : w u = w m := by
    have hs := balance_sum_neighbors G w hbal t
    have heq : (∑ x ∈ G.neighborFinset t, w x) =
        ∑ _ ∈ G.neighborFinset t, w m := by
      rw [← hs, ht]
      simp [Finset.sum_const, hregular]
    have he := (Finset.sum_eq_sum_iff_of_le (fun x _ ↦ hmax x)).mp heq
      u ((G.mem_neighborFinset t u).mpr htu)
    exact he
  have hreach (t : V) : w t = w m := by
    have hr := (SimpleGraph.reachable_iff_reflTransGen m t).mp (hc.preconnected m t)
    induction hr with
    | refl => rfl
    | tail _ hedge ih => exact hstep _ _ ih hedge
  exact (hreach a).trans (hreach b).symm

include hbal in
/-- A primitive positive balanced weight on a connected graph of degree at
most two is identically one. -/
theorem primitive_weights_one_of_degree_le_two (hpos : ∀ v, 0 < w v)
    (hdegree : ∀ v, G.degree v ≤ 2) (hc : G.Connected)
    (hprimitive : Finset.univ.gcd w = 1) (v : V) : w v = 1 := by
  have hd : w v ∣ Finset.univ.gcd w := Finset.dvd_gcd (fun u _ ↦ by
    rw [weights_equal_of_degree_le_two G w hbal hpos hdegree hc v u])
  rw [hprimitive] at hd
  exact Nat.dvd_one.mp hd

/-- A cycle in a connected graph of maximum degree two contains every vertex. -/
theorem cycle_spans_of_degree_le_two (hconn : G.Connected) (hdegree : ∀ v, G.degree v ≤ 2)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) : ∀ x, x ∈ p.support := by
  intro x
  apply p.mem_verts_toSubgraph.mp
  apply (hconn.preconnected v x).mem_subgraphVerts ?_ p.start_mem_verts_toSubgraph
  intro y hy z hyz
  have heq : p.toSubgraph.neighborSet y = G.neighborSet y := by
    apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset y)
    rw [G.ncard_neighborSet,
      hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp hy)]
    exact hdegree y
  have : z ∈ p.toSubgraph.neighborSet y := by rw [heq]; exact hyz
  exact this

/-- A cycle in a connected graph of maximum degree two contains all edges. -/
theorem cycle_spanning_edges_of_degree_le_two (hconn : G.Connected) (hdegree : ∀ v, G.degree v ≤ 2)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    ∀ x y, G.Adj x y ↔ p.toSubgraph.Adj x y := by
  have hspan := cycle_spans_of_degree_le_two G hconn hdegree p hp
  intro x y
  constructor
  · intro hxy
    have heq : p.toSubgraph.neighborSet x = G.neighborSet x := by
      apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
      rw [G.ncard_neighborSet, hp.ncard_neighborSet_toSubgraph_eq_two (hspan x)]
      exact hdegree x
    have : y ∈ p.toSubgraph.neighborSet x := by rw [heq]; exact hxy
    exact this
  · exact p.toSubgraph.adj_sub

/-- A finite connected graph in which every vertex has degree two has a
cycle containing every vertex. -/
theorem exists_spanning_cycle_of_degree_two (hc : G.Connected)
    (hdegree : ∀ v, G.degree v = 2) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∀ x, x ∈ p.support := by
  classical
  obtain ⟨v⟩ := hc.nonempty
  have hpos : 0 < G.degree v := by rw [hdegree]; decide
  obtain ⟨u, hu⟩ := (G.degree_pos_iff_exists_adj v).mp hpos
  let : Nontrivial V := ⟨⟨v, u, hu.ne⟩⟩
  have hnacyc : ¬G.IsAcyclic := by
    intro hacyc
    have ht : G.IsTree := ⟨hc, hacyc⟩
    obtain ⟨a, ha⟩ := ht.exists_vert_degree_one_of_nontrivial
    rw [hdegree] at ha
    contradiction
  obtain ⟨a, p, hp⟩ := (not_isAcyclic_iff_exists_isCycle).mp hnacyc
  exact ⟨a,p,hp,cycle_spans_of_degree_le_two G hc (fun x ↦ (hdegree x).le) p hp⟩

include hbal in
theorem no_two_heavier_neighbors {v a b : V} (ha : G.Adj v a)
    (hb : G.Adj v b) (hab : a ≠ b) (hva : w v < w a) (hvb : w v < w b) : False := by
  have h := two_neighbor_weights_le_twice G w hbal ha hb hab
  omega

include hbal in
theorem weight_le_of_degree_ge_three {v a : V} (ha : G.Adj v a)
    (hdeg : 3 ≤ G.degree v) : w a ≤ w v := by
  classical
  by_contra h
  have hlarge : w v < w a := Nat.lt_of_not_ge h
  have hamem : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr ha
  have hcard : 1 < ((G.neighborFinset v).erase a).card := by
    rw [Finset.card_erase_of_mem hamem, card_neighborFinset_eq_degree]
    omega
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp hcard
  have hb' := Finset.mem_erase.mp hb
  have hc' := Finset.mem_erase.mp hc
  exact unique_other_neighbor_of_heavier G w hbal ha
    ((G.mem_neighborFinset v b).mp hb'.2) ((G.mem_neighborFinset v c).mp hc'.2)
    hb'.1.symm hc'.1.symm hbc hlarge

include hbal in
theorem two_lower_neighbors_at_branch (hpos : ∀ v, 0 < w v)
    {v a b c : V} (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hdeg : 3 ≤ G.degree v) :
    (w a < w v ∧ w b < w v) ∨ (w a < w v ∧ w c < w v) ∨
      (w b < w v ∧ w c < w v) := by
  have ha' := weight_le_of_degree_ge_three G w hbal ha hdeg
  have hb' := weight_le_of_degree_ge_three G w hbal hb hdeg
  have hc' := weight_le_of_degree_ge_three G w hbal hc hdeg
  have hsum := three_neighbor_weights_le_twice G w hbal ha hb hc hab hac hbc
  have hp1 := hpos a
  have hp2 := hpos b
  have hp3 := hpos c
  omega

include hbal in
/-- Every branching vertex has two distinct neighbors of smaller weight. -/
theorem exists_two_lower_neighbors (hpos : ∀ v, 0 < w v)
    (v : V) (hdeg : 3 ≤ G.degree v) :
    ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ w a < w v ∧ w b < w v := by
  classical
  have hc : 2 < (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    omega
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hc
  have ha' := (G.mem_neighborFinset v a).mp ha
  have hb' := (G.mem_neighborFinset v b).mp hb
  have hc' := (G.mem_neighborFinset v c).mp hc
  rcases two_lower_neighbors_at_branch G w hbal hpos ha' hb' hc' hab hac hbc hdeg with
    h | h | h
  · exact ⟨a,b,hab,ha',hb',h.1,h.2⟩
  · exact ⟨a,c,hac,ha',hc',h.1,h.2⟩
  · exact ⟨b,c,hbc,hb',hc',h.1,h.2⟩

include hbal in
theorem degree_four_primitive_weights (hpos : ∀ v, 0 < w v) (hc : G.Connected)
    (hprimitive : Finset.univ.gcd w = 1) (v : V) (hdegree : G.degree v = 4) :
    w v = 2 ∧ ∀ u, G.Adj v u → w u = 1 := by
  classical
  have hdegpos : 0 < G.degree v := by rw [hdegree]; decide
  obtain ⟨a, ha⟩ := (G.degree_pos_iff_exists_adj v).mp hdegpos
  have he : w v = 2 * w a :=
    (degree_four_neighbors_are_leaves G w hbal hpos v hdegree ha).1
  have hd : w a ∣ Finset.univ.gcd w := Finset.dvd_gcd (fun t _ ↦ by
    rcases degree_four_graph_is_star G w hbal hpos hc v hdegree t with rfl | ht
    · rw [he]; exact dvd_mul_left _ _
    · have ht' := (degree_four_neighbors_are_leaves G w hbal hpos v hdegree ht).1
      have hweight : w t = w a := by omega
      rw [hweight])
  rw [hprimitive] at hd
  have hone := Nat.dvd_one.mp hd
  constructor
  · rw [he, hone]
  · intro u hu
    have hu' := (degree_four_neighbors_are_leaves G w hbal hpos v hdegree hu).1
    omega

end ComplexGeometry.IntersectionMatrix
