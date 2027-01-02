module

import ComplexGeometry.Algebra.IntersectionMatrix.BalancedClassification
public import Mathlib.Combinatorics.SimpleGraph.Paths
import ComplexGeometry.Algebra.IntersectionMatrix.BalancedGraph
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-! # Descending arms in positive balanced graphs -/

@[expose] public noncomputable section

open Function SimpleGraph
open scoped Classical
namespace ComplexGeometry.IntersectionMatrix

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ)
  (hbal : ∀ v, 2 * w v = ∑ u, if G.Adj v u then w u else 0)

include hbal in
/-- A vertex with a heavier neighbor and a second neighbor has degree two. -/
theorem degree_two_of_heavier_and_other {v a b : V} (ha : G.Adj v a)
    (hb : G.Adj v b) (hab : a ≠ b) (hheavy : w v < w a) : G.degree v = 2 := by
  classical
  have hcover (t : V) (ht : G.Adj v t) : t = a ∨ t = b := by
    by_contra hn
    have hta : t ≠ a := fun he ↦ hn (.inl he)
    have htb : t ≠ b := fun he ↦ hn (.inr he)
    exact unique_other_neighbor_of_heavier G w hbal ha hb ht hab hta.symm htb.symm hheavy
  have heq : G.neighborFinset v = {a,b} := by
    ext t
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hcover t, fun ht ↦ ht.elim (fun h ↦ h ▸ ha) (fun h ↦ h ▸ hb)⟩
  rw [← card_neighborFinset_eq_degree, heq]
  simp [hab]

include hbal in
private theorem exists_descending_arm {a v : V} (ha : G.Adj v a) (hheavy : w v < w a) :
    ∃ (z : V) (p : G.Walk v z),
      (∀ t ∈ p.support, w t ≤ w v) ∧
      p.support.Pairwise (fun x y ↦ w y < w x) ∧
      (∀ t ∈ p.support, t ≠ z → G.degree t = 2) ∧ G.degree z = 1 := by
  classical
  have hind : ∀ n, ∀ {a v : V}, w v = n → G.Adj v a → w v < w a →
      ∃ (z : V) (p : G.Walk v z),
        (∀ t ∈ p.support, w t ≤ w v) ∧
        p.support.Pairwise (fun x y ↦ w y < w x) ∧
        (∀ t ∈ p.support, t ≠ z → G.degree t = 2) ∧ G.degree z = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a v hv ha hheavy
      by_cases hleaf : ∀ t, G.Adj v t → t = a
      · refine ⟨v, .nil, ?_, ?_, ?_, ?_⟩
        · simp
        · simp
        · simp
        · apply degree_eq_one_iff_existsUnique_adj.mpr
          exact ⟨a, ha, fun t ht ↦ hleaf t ht⟩
      · push Not at hleaf
        obtain ⟨b, hb, hne⟩ := hleaf
        have hless : w b < w v :=
          lower_neighbor_of_heavier G w hbal ha hb hne.symm hheavy
        obtain ⟨z,p,hbound,hpair,hinterior,hend⟩ := ih (w b) (by omega) rfl hb.symm hless
        refine ⟨z, .cons hb p, ?_, ?_, ?_, hend⟩
        · intro t ht
          rw [Walk.support_cons, List.mem_cons] at ht
          rcases ht with rfl | ht
          · rfl
          · exact le_trans (hbound t ht) (Nat.le_of_lt hless)
        · rw [Walk.support_cons, List.pairwise_cons]
          exact ⟨fun t ht ↦ lt_of_le_of_lt (hbound t ht) hless, hpair⟩
        · intro t ht htz
          rw [Walk.support_cons, List.mem_cons] at ht
          rcases ht with rfl | ht
          · exact degree_two_of_heavier_and_other G w hbal ha hb hne.symm hheavy
          · exact hinterior t ht htz
  exact hind (w v) rfl ha hheavy

include hbal in
/-- A descending edge extends to a simple descending path ending at a leaf. -/
theorem exists_descending_path {a v : V} (ha : G.Adj v a) (hheavy : w v < w a) :
    ∃ (z : V) (p : G.Walk v z), p.IsPath ∧
      (∀ t ∈ p.support, w t < w a) ∧
      p.support.Pairwise (fun x y ↦ w y < w x) ∧
      (∀ t ∈ p.support, t ≠ z → G.degree t = 2) ∧ G.degree z = 1 := by
  obtain ⟨z,p,hbound,hpair,hinterior,hend⟩ := exists_descending_arm G w hbal ha hheavy
  have hnodup : p.support.Nodup := by
    apply hpair.imp
    intro x y h hxy
    subst y
    exact (Nat.lt_irrefl _) h
  refine ⟨z,p,(Walk.isPath_def p).mpr hnodup,?_,hpair,hinterior,hend⟩
  exact fun t ht ↦ lt_of_le_of_lt (hbound t ht) hheavy

omit [Fintype V] in
/-- Every vertex on a descending walk has a heavier adjacent predecessor,
either the parent of the initial vertex or an earlier vertex of the walk. -/
private theorem descending_walk_predecessor {v z : V} (p : G.Walk v z)
    (hpair : p.support.Pairwise (fun x y ↦ w y < w x)) :
    ∀ {a : V}, G.Adj v a → w v < w a → ∀ t ∈ p.support,
      ∃ r, G.Adj t r ∧ w t < w r ∧
        ((r = a ∧ t = v) ∨ (r ∈ p.support ∧ w r < w a)) := by
  induction p with
  | nil =>
    intro a ha hwa t ht
    simp only [Walk.support_nil, List.mem_singleton] at ht
    subst t
    exact ⟨a, ha, hwa, .inl ⟨rfl,rfl⟩⟩
  | @cons v u z hvu p ih =>
    intro a ha hwa t ht
    rw [Walk.support_cons, List.pairwise_cons] at hpair
    rw [Walk.support_cons, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨a, ha, hwa, .inl ⟨rfl,rfl⟩⟩
    · have hvu' : w u < w v := hpair.1 u p.start_mem_support
      obtain ⟨r, htr, hwr, hr⟩ := ih hpair.2 hvu.symm hvu' t ht
      refine ⟨r, htr, hwr, .inr ⟨?_, ?_⟩⟩
      · rw [Walk.support_cons, List.mem_cons]
        rcases hr with ⟨rfl,_⟩ | ⟨hr,_⟩
        · exact .inl rfl
        · exact .inr hr
      · rcases hr with ⟨rfl,_⟩ | ⟨hr,_⟩
        · exact hwa
        · exact lt_trans (hpair.1 r hr) hwa

include hbal in
/-- Descending walks starting at distinct neighbors of one vertex are disjoint. -/
theorem descending_walks_disjoint {a v u z₁ z₂ : V}
    (hv : G.Adj v a) (hu : G.Adj u a) (hva : w v < w a) (hua : w u < w a) (hvu : v ≠ u)
    (p : G.Walk v z₁) (q : G.Walk u z₂)
    (hp : p.support.Pairwise (fun x y ↦ w y < w x))
    (hq : q.support.Pairwise (fun x y ↦ w y < w x)) :
    p.support.Disjoint q.support := by
  classical
  apply List.disjoint_left.mpr
  intro t htp htq
  let S := p.support.toFinset ∩ q.support.toFinset
  have htS : t ∈ S := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr htp,List.mem_toFinset.mpr htq⟩
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image S w ⟨t,htS⟩
  have hxp : x ∈ p.support := List.mem_toFinset.mp (Finset.mem_inter.mp hx).1
  have hxq : x ∈ q.support := List.mem_toFinset.mp (Finset.mem_inter.mp hx).2
  obtain ⟨r,hxr,hwr,hr⟩ := descending_walk_predecessor G w p hp hv hva x hxp
  obtain ⟨s,hxs,hws,hs⟩ := descending_walk_predecessor G w q hq hu hua x hxq
  have hrs : r ≠ s := by
    intro heq
    rcases hr with ⟨hra,hxv⟩ | ⟨hrp,hrw⟩ <;>
      rcases hs with ⟨hsa,hxu⟩ | ⟨hsq,hsw⟩
    · exact hvu (hxv.symm.trans hxu)
    · rw [← heq, hra] at hsw
      exact (Nat.lt_irrefl _) hsw
    · rw [heq, hsa] at hrw
      exact (Nat.lt_irrefl _) hrw
    · have hrsS : r ∈ S := Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr hrp, List.mem_toFinset.mpr (heq ▸ hsq)⟩
      have := hmax r hrsS
      omega
  exact no_two_heavier_neighbors G w hbal hxr hxs hrs hwr hws

include hbal in
/-- A branch vertex has two disjoint descending paths ending at distinct leaves. -/
theorem exists_two_disjoint_descending_arms (hpos : ∀ v, 0 < w v)
    (v : V) (hdeg : 3 ≤ G.degree v) :
    ∃ (a b z₁ z₂ : V) (p : G.Walk a z₁) (q : G.Walk b z₂),
      G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ z₁ ≠ z₂ ∧
      p.IsPath ∧ q.IsPath ∧
      p.support.Pairwise (fun x y ↦ w y < w x) ∧
      q.support.Pairwise (fun x y ↦ w y < w x) ∧
      p.support.Disjoint q.support ∧
      (∀ t ∈ p.support, w t < w v) ∧ (∀ t ∈ q.support, w t < w v) ∧
      (∀ t ∈ p.support, t ≠ z₁ → G.degree t = 2) ∧
      (∀ t ∈ q.support, t ≠ z₂ → G.degree t = 2) ∧
      G.degree z₁ = 1 ∧ G.degree z₂ = 1 := by
  obtain ⟨a,b,hab,ha,hb,hva,hvb⟩ := exists_two_lower_neighbors G w hbal hpos v hdeg
  obtain ⟨z₁,p,hp,hpw,hpp,hpi,hpe⟩ := exists_descending_path G w hbal ha.symm hva
  obtain ⟨z₂,q,hq,hqw,hqp,hqi,hqe⟩ := exists_descending_path G w hbal hb.symm hvb
  have hdis := descending_walks_disjoint G w hbal ha.symm hb.symm hva hvb hab p q hpp hqp
  have hzne : z₁ ≠ z₂ := by
    intro he
    subst z₂
    exact List.disjoint_left.mp hdis p.end_mem_support q.end_mem_support
  exact ⟨a,b,z₁,z₂,p,q,ha,hb,hab,hzne,hp,hq,hpp,hqp,hdis,hpw,hqw,hpi,hqi,hpe,hqe⟩

include hbal in
/-- On a descending walk, every three consecutive weights have equal drops. -/
theorem descending_walk_weight_recurrence {v z : V} (p : G.Walk v z)
    (hp : p.support.Pairwise (fun x y ↦ w y < w x)) (i : ℕ) (hi : i + 2 ≤ p.length) :
    w (p.getVert i) + w (p.getVert (i + 2)) = 2 * w (p.getVert (i + 1)) := by
  have hfirst : w (p.getVert (i + 1)) < w (p.getVert i) := by
    rw [p.getVert_eq_support_getElem (by omega : i + 1 ≤ p.length),
      p.getVert_eq_support_getElem (by omega : i ≤ p.length)]
    exact (List.pairwise_iff_getElem.mp hp) i (i + 1)
      (by rw [p.length_support]; omega) (by rw [p.length_support]; omega) (by omega)
  have hlast : w (p.getVert (i + 2)) < w (p.getVert i) := by
    rw [p.getVert_eq_support_getElem (by omega : i + 2 ≤ p.length),
      p.getVert_eq_support_getElem (by omega : i ≤ p.length)]
    exact (List.pairwise_iff_getElem.mp hp) i (i + 2)
      (by rw [p.length_support]; omega) (by rw [p.length_support]; omega) (by omega)
  have hne : p.getVert i ≠ p.getVert (i + 2) := by
    intro he
    rw [he] at hlast
    exact (Nat.lt_irrefl _) hlast
  exact two_neighbors_of_heavier_balance G w hbal
    (p.adj_getVert_succ (i := i) (by omega)).symm
    (by simpa [Nat.add_assoc] using p.adj_getVert_succ (i := i + 1) (by omega)) hne hfirst

end ComplexGeometry.IntersectionMatrix
