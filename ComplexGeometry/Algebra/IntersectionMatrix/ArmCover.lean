module

import ComplexGeometry.Algebra.IntersectionMatrix.BalancedArms
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import ComplexGeometry.Algebra.IntersectionMatrix.BalancedGraph
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-! # Covering balanced graphs by descending arms -/

@[expose] public noncomputable section

open Function SimpleGraph
open scoped Classical
namespace ComplexGeometry.IntersectionMatrix

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ)
  (hbal : ∀ v, 2 * w v = ∑ u, if G.Adj v u then w u else 0)

/-- A simple path descending from a root to a leaf. -/
structure DescendingArm (root : V) where
  start : V
  finish : V
  path : G.Walk start finish
  root_adj : G.Adj root start
  start_lt : w start < w root
  path_simple : path.IsPath
  path_descending : path.support.Pairwise (fun x y ↦ w y < w x)
  root_greater : ∀ t ∈ path.support, w t < w root
  interior_degree : ∀ t ∈ path.support, t ≠ finish → G.degree t = 2
  leaf_degree : G.degree finish = 1

include hbal in
theorem exists_arm {root start : V} (h : G.Adj root start) (hl : w start < w root) :
    ∃ A : DescendingArm G w root, A.start = start := by
  obtain ⟨z,p,hpath,hbound,hpair,hinterior,hend⟩ := exists_descending_path G w hbal h.symm hl
  exact ⟨⟨start,z,p,h,hl,hpath,hpair,hbound,hinterior,hend⟩,rfl⟩

include hbal in
theorem arms_disjoint {root : V} (A B : DescendingArm G w root) (hne : A.start ≠ B.start) :
    A.path.support.Disjoint B.path.support :=
  descending_walks_disjoint G w hbal A.root_adj.symm B.root_adj.symm A.start_lt B.start_lt
    hne A.path B.path A.path_descending B.path_descending

include hbal in
theorem arms_end_ne {root : V} (A B : DescendingArm G w root) (hne : A.start ≠ B.start) :
    A.finish ≠ B.finish := by
  intro h
  have hd := arms_disjoint G w hbal A B hne
  apply List.disjoint_left.mp hd A.path.end_mem_support
  rw [h] at *
  exact B.path.end_mem_support

include hbal in
theorem three_arms {root a b c : V} (ha : G.Adj root a) (hb : G.Adj root b)
    (hc : G.Adj root c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwa : w a < w root) (hwb : w b < w root) (hwc : w c < w root) :
    ∃ A B C : DescendingArm G w root,
      A.start = a ∧ B.start = b ∧ C.start = c ∧
      A.path.support.Disjoint B.path.support ∧ A.path.support.Disjoint C.path.support ∧
      B.path.support.Disjoint C.path.support := by
  obtain ⟨A,hA⟩ := exists_arm G w hbal ha hwa
  obtain ⟨B,hB⟩ := exists_arm G w hbal hb hwb
  obtain ⟨C,hC⟩ := exists_arm G w hbal hc hwc
  refine ⟨A,B,C,hA,hB,hC,?_,?_,?_⟩
  · apply arms_disjoint G w hbal A B
    simpa [hA,hB] using hab
  · apply arms_disjoint G w hbal A C
    simpa [hA,hC] using hac
  · apply arms_disjoint G w hbal B C
    simpa [hB,hC] using hbc

/-- The root attached to an arm is again a simple path. -/
theorem DescendingArm.rooted_isPath {root : V} (A : DescendingArm G w root) :
    (SimpleGraph.Walk.cons A.root_adj A.path).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  rw [SimpleGraph.Walk.support_cons, List.nodup_cons]
  constructor
  · intro hr
    exact (Nat.lt_irrefl _) (A.root_greater root hr)
  · exact A.path_simple.support_nodup

/-- Every edge leaving a non-root point of an arm is an edge of the rooted path. -/
theorem DescendingArm.rooted_edge_of_adj {root : V} (A : DescendingArm G w root)
    {t u : V} (ht : t ∈ A.path.support) (htu : G.Adj t u) :
    (SimpleGraph.Walk.cons A.root_adj A.path).toSubgraph.Adj t u := by
  classical
  let p := SimpleGraph.Walk.cons A.root_adj A.path
  have hp : p.IsPath := A.rooted_isPath
  have hroot : t ≠ root := by
    intro he
    subst t
    exact (Nat.lt_irrefl _) (A.root_greater root ht)
  have ht' : t ∈ p.support := by simp [p, ht]
  have hcard : (p.toSubgraph.neighborSet t).ncard = G.degree t := by
    by_cases hend : t = A.finish
    · subst t
      rw [hp.neighborSet_toSubgraph_endpoint (by simp [p]), Set.ncard_singleton, A.leaf_degree]
    · obtain ⟨k,hk,hkle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ht'
      have hk0 : k ≠ 0 := by
        intro he
        subst k
        simp only [SimpleGraph.Walk.getVert_zero] at hk
        exact hroot hk.symm
      have hklt : k < p.length := by
        by_contra hn
        have he : k = p.length := by omega
        rw [he, SimpleGraph.Walk.getVert_length] at hk
        exact hend hk.symm
      have hn := hp.ncard_neighborSet_toSubgraph_internal_eq_two hk0 hklt
      rw [hk] at hn
      rw [hn, A.interior_degree t ht hend]
  have heq : p.toSubgraph.neighborSet t = G.neighborSet t := by
    apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset t)
    rw [G.ncard_neighborSet, hcard]
  have hu : u ∈ p.toSubgraph.neighborSet t := by rw [heq]; exact htu
  exact hu

/-- Every edge leaving a non-root point of an arm stays on that arm or
returns to its root. -/
theorem DescendingArm.neighbor_mem_or_root {root : V} (A : DescendingArm G w root)
    {t u : V} (ht : t ∈ A.path.support) (htu : G.Adj t u) :
    u = root ∨ u ∈ A.path.support := by
  let p := SimpleGraph.Walk.cons A.root_adj A.path
  have hu : u ∈ p.toSubgraph.neighborSet t := DescendingArm.rooted_edge_of_adj G w A ht htu
  have hu' : u ∈ p.toSubgraph.verts := p.toSubgraph.neighborSet_subset_verts t hu
  have hu'' : u ∈ p.support := p.mem_verts_toSubgraph.mp hu'
  simpa [p] using hu''

/-- Three distinct arms exhaust a degree-three root in a connected graph. -/
theorem three_arms_cover (hc : G.Connected) {root : V}
    (A B C : DescendingArm G w root) (hdeg : G.degree root = 3)
    (hab : A.start ≠ B.start) (hac : A.start ≠ C.start) (hbc : B.start ≠ C.start) :
    ∀ t, t = root ∨ t ∈ A.path.support ∨ t ∈ B.path.support ∨ t ∈ C.path.support := by
  classical
  have hsub : ({A.start,B.start,C.start} : Finset V) ⊆ G.neighborFinset root := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact (G.mem_neighborFinset root A.start).mpr A.root_adj
    · exact (G.mem_neighborFinset root B.start).mpr B.root_adj
    · exact (G.mem_neighborFinset root C.start).mpr C.root_adj
  have hset : ({A.start,B.start,C.start} : Finset V) = G.neighborFinset root := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [card_neighborFinset_eq_degree, hdeg,
      Finset.card_triple_eq_three_iff.mpr ⟨hab,hac,hbc⟩]
  intro t
  have hr := (SimpleGraph.reachable_iff_reflTransGen root t).mp (hc.preconnected root t)
  induction hr with
  | refl => exact .inl rfl
  | tail _ hedge ih =>
    rcases ih with h | h | h | h
    · rcases h with rfl
      have hm := (G.mem_neighborFinset _ _).mpr hedge
      rw [← hset] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact .inr (.inl A.path.start_mem_support)
      · exact .inr (.inr (.inl B.path.start_mem_support))
      · exact .inr (.inr (.inr C.path.start_mem_support))
    · rcases DescendingArm.neighbor_mem_or_root G w A h hedge with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · rcases DescendingArm.neighbor_mem_or_root G w B h hedge with h | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
    · rcases DescendingArm.neighbor_mem_or_root G w C h hedge with h | h
      · exact .inl h
      · exact .inr (.inr (.inr h))

include hbal in
/-- There are no edges between distinct descending arms of the same root. -/
theorem arms_no_cross_edge {root : V} (A B : DescendingArm G w root)
    (hne : A.start ≠ B.start) {x y : V}
    (hx : x ∈ A.path.support) (hy : y ∈ B.path.support) : ¬G.Adj x y := by
  intro h
  rcases DescendingArm.neighbor_mem_or_root G w A hx h with he | hyA
  · subst y
    exact (Nat.lt_irrefl _) (B.root_greater root hy)
  · exact List.disjoint_left.mp (arms_disjoint G w hbal A B hne) hyA hy

include hbal in
/-- Three descending neighbors of a degree-three root determine a covering
by three disjoint arms with no edges between them. -/
theorem three_arms_cover_and_separate (hconn : G.Connected) {root a b c : V}
    (hdeg : G.degree root = 3) (ha : G.Adj root a) (hb : G.Adj root b)
    (hc : G.Adj root c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwa : w a < w root) (hwb : w b < w root) (hwc : w c < w root) :
    ∃ A B C : DescendingArm G w root,
      A.start = a ∧ B.start = b ∧ C.start = c ∧
      A.path.support.Disjoint B.path.support ∧ A.path.support.Disjoint C.path.support ∧
      B.path.support.Disjoint C.path.support ∧
      (∀ t, t = root ∨ t ∈ A.path.support ∨ t ∈ B.path.support ∨ t ∈ C.path.support) ∧
      (∀ x ∈ A.path.support, ∀ y ∈ B.path.support, ¬G.Adj x y) ∧
      (∀ x ∈ A.path.support, ∀ y ∈ C.path.support, ¬G.Adj x y) ∧
      (∀ x ∈ B.path.support, ∀ y ∈ C.path.support, ¬G.Adj x y) := by
  obtain ⟨A,B,C,hA,hB,hC,hAB,hAC,hBC⟩ :=
    three_arms G w hbal ha hb hc hab hac hbc hwa hwb hwc
  have hAB' : A.start ≠ B.start := by simpa [hA,hB] using hab
  have hAC' : A.start ≠ C.start := by simpa [hA,hC] using hac
  have hBC' : B.start ≠ C.start := by simpa [hB,hC] using hbc
  refine ⟨A,B,C,hA,hB,hC,hAB,hAC,hBC,three_arms_cover G w hconn A B C hdeg hAB' hAC' hBC',?_,?_,?_⟩
  · intro x hx y hy
    exact arms_no_cross_edge G w hbal A B hAB' hx hy
  · intro x hx y hy
    exact arms_no_cross_edge G w hbal A C hAC' hx hy
  · intro x hx y hy
    exact arms_no_cross_edge G w hbal B C hBC' hx hy

include hbal in
/-- A degree-three root whose neighbors are all lighter is covered by three
pairwise disjoint descending arms without cross edges. -/
theorem three_strict_arms_cover (hconn : G.Connected) (root : V)
    (hdeg : G.degree root = 3) (hstrict : ∀ t, G.Adj root t → w t < w root) :
    ∃ A B C : DescendingArm G w root,
      A.start ≠ B.start ∧ A.start ≠ C.start ∧ B.start ≠ C.start ∧
      A.path.support.Disjoint B.path.support ∧ A.path.support.Disjoint C.path.support ∧
      B.path.support.Disjoint C.path.support ∧
      (∀ t, t = root ∨ t ∈ A.path.support ∨ t ∈ B.path.support ∨ t ∈ C.path.support) ∧
      (∀ x ∈ A.path.support, ∀ y ∈ B.path.support, ¬G.Adj x y) ∧
      (∀ x ∈ A.path.support, ∀ y ∈ C.path.support, ¬G.Adj x y) ∧
      (∀ x ∈ B.path.support, ∀ y ∈ C.path.support, ¬G.Adj x y) := by
  classical
  have ht : 2 < (G.neighborFinset root).card := by
    rw [card_neighborFinset_eq_degree,hdeg]
    decide
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp ht
  have ha' := (G.mem_neighborFinset root a).mp ha
  have hb' := (G.mem_neighborFinset root b).mp hb
  have hc' := (G.mem_neighborFinset root c).mp hc
  obtain ⟨A,B,C,hA,hB,hC,hAB,hAC,hBC,hcov,heAB,heAC,heBC⟩ :=
    three_arms_cover_and_separate G w hbal hconn hdeg ha' hb' hc' hab hac hbc
      (hstrict a ha') (hstrict b hb') (hstrict c hc')
  exact ⟨A,B,C,by simpa [hA,hB] using hab,by simpa [hA,hC] using hac,
    by simpa [hB,hC] using hbc,hAB,hAC,hBC,hcov,heAB,heAC,heBC⟩

include hbal in
/-- The first step of a nontrivial descending arm has the same weight drop as its root edge. -/
theorem descending_walk_initial_weight_recurrence {a v z : V} (p : G.Walk v z)
    (ha : G.Adj v a) (hheavy : w v < w a)
    (hp : p.support.Pairwise (fun x y ↦ w y < w x)) (hpos : 0 < p.length) :
    w a + w (p.getVert 1) = 2 * w v := by
  have hadj : G.Adj v (p.getVert 1) := by
    simpa using p.adj_getVert_succ (i := 0) hpos
  have hlt : w (p.getVert 1) < w v := by
    have h := (List.pairwise_iff_getElem.mp hp) 0 1
      (by rw [p.length_support]; omega) (by rw [p.length_support]; omega) (by omega)
    simpa [← p.getVert_eq_support_getElem (by omega : 0 ≤ p.length),
      ← p.getVert_eq_support_getElem (by omega : 1 ≤ p.length)] using h
  have hne : a ≠ p.getVert 1 := by
    intro he
    rw [he] at hheavy
    omega
  exact two_neighbors_of_heavier_balance G w hbal ha hadj hne hheavy


end ComplexGeometry.IntersectionMatrix
