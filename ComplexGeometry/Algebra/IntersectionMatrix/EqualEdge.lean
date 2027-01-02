module

import ComplexGeometry.Algebra.IntersectionMatrix.ArmLengths
import ComplexGeometry.Algebra.IntersectionMatrix.SpanningPath
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import ComplexGeometry.Algebra.IntersectionMatrix.BalancedClassification
import ComplexGeometry.Algebra.IntersectionMatrix.BalancedDegree
import ComplexGeometry.Algebra.IntersectionMatrix.BalancedGraph
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-! # Equal-weight edges in positive balanced graphs -/

@[expose] public noncomputable section

open Function SimpleGraph
open scoped Classical
namespace ComplexGeometry.IntersectionMatrix

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ)
  (hbal : ∀ v, 2 * w v = ∑ u, if G.Adj v u then w u else 0)

include hbal in
/-- Each endpoint of an equal-weight edge has degree two or three. -/
theorem degree_of_equal_neighbor (hpos : ∀ t, 0 < w t) {v a : V}
    (ha : G.Adj v a) (he : w a = w v) : G.degree v = 2 ∨ G.degree v = 3 := by
  have hle := degree_le_four G w hbal hpos v
  have hne₁ : G.degree v ≠ 1 := by
    intro hdeg
    obtain ⟨u,hu,huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
    have hleaf : ∀ t, G.Adj v t → t = a := by
      intro t ht
      exact (huniq t ht).trans (huniq a ha).symm
    have hdouble := (twice_eq_neighbor_iff_leaf G w hbal hpos ha).mpr hleaf
    have hp := hpos v
    omega
  have hne₄ : G.degree v ≠ 4 := by
    intro hdeg
    have hdouble := (degree_four_neighbors_are_leaves G w hbal hpos v hdeg ha).1
    have hp := hpos v
    omega
  have hp : 0 < G.degree v := ha.degree_pos_left
  omega

include hbal in
/-- Two further neighbors of an equal-weight edge are leaves of half weight. -/
theorem equal_neighbor_two_leaves (hpos : ∀ t, 0 < w t) {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (he : w a = w v) :
    2 * w b = w v ∧ 2 * w c = w v ∧
    (∀ t, G.Adj b t → t = v) ∧ (∀ t, G.Adj c t → t = v) := by
  have hsum := three_neighbor_weights_le_twice G w hbal ha hb hc hab hac hbc
  have hb' := neighbor_weight_le_twice G w hbal hb.symm
  have hc' := neighbor_weight_le_twice G w hbal hc.symm
  have hwb : 2 * w b = w v := by omega
  have hwc : 2 * w c = w v := by omega
  exact ⟨hwb,hwc,
    (twice_eq_neighbor_iff_leaf G w hbal hpos hb.symm).mp hwb,
    (twice_eq_neighbor_iff_leaf G w hbal hpos hc.symm).mp hwc⟩

include hbal in
/-- At a vertex with an equal-weight neighbor, every other neighbor has the
same weight or is a leaf of half weight. -/
theorem equal_neighbor_dichotomy (hpos : ∀ t, 0 < w t) {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (he : w a = w v) :
    w b = w v ∨ (2 * w b = w v ∧ ∀ t, G.Adj b t → t = v) := by
  classical
  by_cases hw : w b = w v
  · exact .inl hw
  · right
    have hab : a ≠ b := by intro h; subst b; exact hw he
    rcases degree_of_equal_neighbor G w hbal hpos ha he with hdeg | hdeg
    · have hsum := two_neighbor_eq_of_degree_two G w hbal ha hb hab hdeg
      omega
    · have hnot : ¬G.neighborFinset v ⊆ ({a,b} : Finset V) := by
        intro hsub
        have hc := Finset.card_le_card hsub
        rw [card_neighborFinset_eq_degree,hdeg] at hc
        have hp : ({a,b} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨c,hcmem,hcnot⟩ := Finset.not_subset.mp hnot
      have hc : G.Adj v c := (G.mem_neighborFinset v c).mp hcmem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcnot
      have hcase := equal_neighbor_two_leaves G w hbal hpos ha hb hc hab (Ne.symm hcnot.1)
        (Ne.symm hcnot.2) he
      exact ⟨hcase.1,hcase.2.2.1⟩

include hbal in
/-- An equal-weight edge in a connected positive balanced graph makes every
vertex either equal-weight with an equal-weight neighbor, or a half-weight
leaf attached to such a vertex. -/
theorem equal_edge_global_cover (hpos : ∀ t, 0 < w t) (hconn : G.Connected)
    {root a : V} (ha : G.Adj root a) (he : w a = w root) :
    ∀ x, (w x = w root ∧ ∃ y, G.Adj x y ∧ w y = w root) ∨
      (2 * w x = w root ∧ ∃ y, G.Adj x y ∧ w y = w root ∧
        (∃ z, G.Adj y z ∧ w z = w root) ∧ ∀ t, G.Adj x t → t = y) := by
  intro x
  have hr := (SimpleGraph.reachable_iff_reflTransGen root x).mp (hconn.preconnected root x)
  induction hr with
  | refl => exact .inl ⟨rfl,a,ha,he⟩
  | @tail v u hpath hedge ih =>
    rcases ih with ⟨hv, a, hva, hwa⟩ | ⟨hv, a, hva, hwa, hparent, honly⟩
    · have heq : w a = w v := hwa.trans hv.symm
      rcases equal_neighbor_dichotomy G w hbal hpos hva hedge heq with hu | ⟨hu,hleaf⟩
      · exact .inl ⟨hu.trans hv,v,hedge.symm,hv⟩
      · exact .inr ⟨by omega,v,hedge.symm,hv,⟨a,hva,hwa⟩,hleaf⟩
    · have hu : u = a := honly u hedge
      subst u
      exact .inl ⟨hwa,hparent⟩

include hbal in
/-- If an equal-weight edge starts at a branch vertex, primitive weights are
2 on the equal-weight subgraph and 1 on the attached leaves. -/
theorem equal_edge_primitive_weights (hpos : ∀ t, 0 < w t) (hconn : G.Connected)
    {root a : V} (ha : G.Adj root a) (he : w a = w root) (hdeg : 3 ≤ G.degree root)
    (hprimitive : Finset.univ.gcd w = 1) :
    w root = 2 ∧ ∀ x,
      (w x = 2 ∧ ∃ y, G.Adj x y ∧ w y = 2) ∨
      (w x = 1 ∧ ∃ y, G.Adj x y ∧ w y = 2 ∧ ∀ t, G.Adj x t → t = y) := by
  obtain ⟨b,c,hbc,hb,hc,hblt,hclt⟩ := exists_two_lower_neighbors G w hbal hpos root hdeg
  have hbhalf : 2 * w b = w root := by
    rcases equal_neighbor_dichotomy G w hbal hpos ha hb he with h | h
    · omega
    · exact h.1
  have hdall : w b ∣ Finset.univ.gcd w := Finset.dvd_gcd (fun x _ ↦ by
    rcases equal_edge_global_cover G w hbal hpos hconn ha he x with h | h
    · rw [h.1, ← hbhalf]
      exact dvd_mul_left _ _
    · have hxb : w x = w b := by omega
      rw [hxb])
  rw [hprimitive] at hdall
  have hb1 := Nat.dvd_one.mp hdall
  have hroot : w root = 2 := by omega
  refine ⟨hroot,?_⟩
  intro x
  rcases equal_edge_global_cover G w hbal hpos hconn ha he x with
    ⟨hx,y,hxy,hy⟩ | ⟨hx,y,hxy,hy,_,hleaf⟩
  · exact .inl ⟨by omega,y,hxy,by omega⟩
  · exact .inr ⟨by omega,y,hxy,by omega,hleaf⟩

include hbal in
/-- The subgraph induced by the equal-weight vertices remains connected. -/
theorem equal_edge_induced_connected (hpos : ∀ t, 0 < w t) (hconn : G.Connected)
    {root a : V} (ha : G.Adj root a) (he : w a = w root) :
    (G.induce {v | w v = w root}).Connected := by
  let s : Set V := {v | w v = w root}
  have hs : ∀ v ∉ s, (G.neighborSet v).Subsingleton := by
    intro v hv x hx y hy
    rcases equal_edge_global_cover G w hbal hpos hconn ha he v with h | h
    · exact (hv h.1).elim
    · obtain ⟨_,p,_,_,_,honly⟩ := h
      exact (honly x hx).trans (honly y hy).symm
  have hpre := hconn.preconnected.induce_of_degree_eq_one hs
  let : Nonempty s := ⟨⟨root,rfl⟩⟩
  exact ⟨hpre⟩

include hbal in
/-- A branch vertex has at most one neighbor of its own weight. -/
theorem equal_neighbor_unique_at_branch (hpos : ∀ t, 0 < w t) {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hea : w a = w v) (heb : w b = w v)
    (hdeg : 3 ≤ G.degree v) : b = a := by
  classical
  by_contra hba
  have hnot : ¬G.neighborFinset v ⊆ ({a,b} : Finset V) := by
    intro hsub
    have hc := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree] at hc
    have hp : ({a,b} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨c,hcmem,hcnot⟩ := Finset.not_subset.mp hnot
  have hc : G.Adj v c := (G.mem_neighborFinset v c).mp hcmem
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcnot
  have hsum := three_neighbor_weights_le_twice G w hbal ha hb hc (Ne.symm hba)
    (Ne.symm hcnot.1) (Ne.symm hcnot.2)
  have hp := hpos c
  omega

include hbal in
/-- In the equal-weight induced graph every vertex has at most two neighbors. -/
theorem equal_weight_induced_degree_le_two (hpos : ∀ t, 0 < w t) (root : V) :
    ∀ v : {v // w v = w root},
      (G.induce {v | w v = w root}).degree v ≤ 2 := by
  classical
  intro v
  let H := G.induce {v | w v = w root}
  by_contra hn
  change ¬ H.degree v ≤ 2 at hn
  have hc : 2 < (H.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    omega
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp hc
  have hx' : G.Adj v.val x.val := (H.mem_neighborFinset v x).mp hx
  have hy' : G.Adj v.val y.val := (H.mem_neighborFinset v y).mp hy
  have hz' : G.Adj v.val z.val := (H.mem_neighborFinset v z).mp hz
  have hxy' : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
  have hxz' : x.val ≠ z.val := fun h ↦ hxz (Subtype.ext h)
  have hyz' : y.val ≠ z.val := fun h ↦ hyz (Subtype.ext h)
  have hsum := three_neighbor_weights_le_twice G w hbal hx' hy' hz' hxy' hxz' hyz'
  have hp := hpos root
  have hv := v.property
  have hxw := x.property
  have hyw := y.property
  have hzw := z.property
  change w v.val = w root at hv
  change w x.val = w root at hxw
  change w y.val = w root at hyw
  change w z.val = w root at hzw
  omega

include hbal in
/-- A branch vertex becomes a leaf in the equal-weight induced graph. -/
theorem equal_edge_branch_induced_degree_one (hpos : ∀ t, 0 < w t) {root a : V}
    (ha : G.Adj root a) (he : w a = w root) (hdeg : 3 ≤ G.degree root) :
    (G.induce {v | w v = w root}).degree ⟨root,rfl⟩ = 1 := by
  classical
  apply degree_eq_one_iff_existsUnique_adj.mpr
  refine ⟨⟨a,he⟩, ha, ?_⟩
  intro b hb
  apply Subtype.ext
  exact equal_neighbor_unique_at_branch G w hbal hpos ha hb he b.property hdeg

include hbal in
/-- The equal-weight vertices of a branch with an equal-weight neighbor form
a simple spanning path, with no additional equal-weight edges. -/
theorem equal_edge_spanning_path (hpos : ∀ t, 0 < w t) (hconn : G.Connected)
    {root a : V} (ha : G.Adj root a) (he : w a = w root) (hdeg : 3 ≤ G.degree root) :
    let s := {v | w v = w root}
    let H := G.induce s
    let r : s := ⟨root,rfl⟩
    ∃ (z : s) (p : H.Walk r z), p.IsPath ∧ r ≠ z ∧ H.degree z = 1 ∧
      (∀ x, x ∈ p.support) ∧ ∀ x y, H.Adj x y ↔ p.toSubgraph.Adj x y := by
  dsimp only
  let s : Set V := {v | w v = w root}
  let H := G.induce s
  let r : s := ⟨root,rfl⟩
  exact exists_spanning_path_of_degree_le_two H
    (equal_edge_induced_connected G w hbal hpos hconn ha he)
    (equal_weight_induced_degree_le_two G w hbal hpos root) r
    (equal_edge_branch_induced_degree_one G w hbal hpos ha he hdeg)

include hbal in
/-- At a degree-two vertex, one equal-weight neighbor forces the other
neighbor to have the same weight. -/
theorem equal_neighbor_degree_two_all_equal {v a : V} (ha : G.Adj v a)
    (he : w a = w v) (hdeg : G.degree v = 2) :
    ∀ b, G.Adj v b → w b = w v := by
  intro b hb
  by_cases hba : b = a
  · simpa [hba] using he
  · have hsum := two_neighbor_eq_of_degree_two G w hbal ha hb (Ne.symm hba) hdeg
    omega

include hbal in
/-- Each equal-weight vertex has degree two in both graphs, or degree three
in the full graph and degree one in the induced graph. -/
theorem equal_edge_induced_degree_cases (hpos : ∀ t, 0 < w t) (hconn : G.Connected)
    {root a : V} (ha : G.Adj root a) (he : w a = w root)
    (v : {v // w v = w root}) :
    let H := G.induce {v | w v = w root}
    (G.degree v.val = 2 ∧ H.degree v = 2) ∨ (G.degree v.val = 3 ∧ H.degree v = 1) := by
  dsimp only
  have hv : w v.val = w root := v.property
  rcases equal_edge_global_cover G w hbal hpos hconn ha he v.val with
    ⟨_,b,hvb,hb⟩ | ⟨hhalf,_,_,_,_,_⟩
  · have hbe : w b = w v.val := hb.trans hv.symm
    rcases degree_of_equal_neighbor G w hbal hpos hvb hbe with hdeg | hdeg
    · left
      refine ⟨hdeg,?_⟩
      have hsub : G.neighborSet v.val ⊆ {t | w t = w root} := by
        intro t ht
        change w t = w root
        exact (equal_neighbor_degree_two_all_equal G w hbal hvb hbe hdeg t ht).trans hv
      simpa [hdeg] using G.degree_induce_of_neighborSet_subset (s := {t | w t = w root}) (v := v) hsub
    · right
      refine ⟨hdeg,?_⟩
      apply degree_eq_one_iff_existsUnique_adj.mpr
      refine ⟨⟨b,hb⟩, hvb, ?_⟩
      intro u hu
      apply Subtype.ext
      exact equal_neighbor_unique_at_branch G w hbal hpos hvb hu hbe
        (u.property.trans hv.symm) (by omega)
  · have hp := hpos root
    omega

end ComplexGeometry.IntersectionMatrix
