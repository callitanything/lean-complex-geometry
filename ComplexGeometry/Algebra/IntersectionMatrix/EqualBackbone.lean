module

import ComplexGeometry.Algebra.IntersectionMatrix.EqualEdge
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-! # The backbone of a primitive equal-weight branch graph -/

@[expose] public noncomputable section

open Function SimpleGraph
open scoped Classical
namespace ComplexGeometry.IntersectionMatrix

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ)
  (hbal : ∀ v, 2 * w v = ∑ u, if G.Adj v u then w u else 0)

/-- A nonendpoint of a spanning path with no extra edges has degree two. -/
theorem spanning_path_nonendpoint_degree_two {root z : V} (p : G.Walk root z)
    (hp : p.IsPath) (hspan : ∀ x, x ∈ p.support)
    (hedges : ∀ x y, G.Adj x y ↔ p.toSubgraph.Adj x y)
    {x : V} (hxroot : x ≠ root) (hxz : x ≠ z) : G.degree x = 2 := by
  obtain ⟨i,hi,hil⟩ := Walk.mem_support_iff_exists_getVert.mp (hspan x)
  have hi0 : i ≠ 0 := by
    intro h
    subst i
    simp only [Walk.getVert_zero] at hi
    exact hxroot hi.symm
  have hilt : i < p.length := by
    by_contra hn
    have he : i = p.length := by omega
    rw [he,Walk.getVert_length] at hi
    exact hxz hi.symm
  have hc := hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hilt
  rw [hi] at hc
  have heq : p.toSubgraph.neighborSet x = G.neighborSet x := by
    ext y
    exact (hedges x y).symm
  rw [← G.ncard_neighborSet, ← heq, hc]

include hbal in
/-- In the equal-weight backbone, the two endpoints are exactly the
branching vertices of the full graph. -/
theorem equal_edge_backbone_branch_iff (hpos : ∀ t, 0 < w t) (hconn : G.Connected)
    {root a : V} (ha : G.Adj root a) (he : w a = w root) (hdeg : 3 ≤ G.degree root) :
    let s := {v | w v = w root}
    let H := G.induce s
    let r : s := ⟨root,rfl⟩
    ∃ (z : s) (p : H.Walk r z), p.IsPath ∧ r ≠ z ∧
      (∀ x, x ∈ p.support) ∧ (∀ x y, H.Adj x y ↔ p.toSubgraph.Adj x y) ∧
      ∀ v : s, G.degree v.val = 3 ↔ v = r ∨ v = z := by
  dsimp only
  let s : Set V := {v | w v = w root}
  let H := G.induce s
  let r : s := ⟨root,rfl⟩
  obtain ⟨z,p,hp,hrz,hzend,hspan,hedges⟩ :=
    equal_edge_spanning_path G w hbal hpos hconn ha he hdeg
  have hrend : H.degree r = 1 := equal_edge_branch_induced_degree_one G w hbal hpos ha he hdeg
  refine ⟨z,p,hp,hrz,hspan,hedges,?_⟩
  intro v
  have hcases := equal_edge_induced_degree_cases G w hbal hpos hconn ha he v
  change (G.degree v.val = 2 ∧ H.degree v = 2) ∨
    (G.degree v.val = 3 ∧ H.degree v = 1) at hcases
  constructor
  · intro hv
    by_contra hne
    push Not at hne
    have hd := spanning_path_nonendpoint_degree_two H p hp hspan hedges hne.1 hne.2
    rcases hcases with ⟨hfull,_⟩ | ⟨_,hind⟩
    · exact (by omega : False).elim
    · have hbad : (1 : ℕ) = 2 := hind.symm.trans hd
      exact (by omega : False).elim
  · intro hv
    rcases hv with rfl | rfl
    · rcases hcases with ⟨_,hind⟩ | ⟨hfull,_⟩
      · have hbad : (2 : ℕ) = 1 := hind.symm.trans hrend
        exact (by omega : False).elim
      · exact hfull
    · rcases hcases with ⟨_,hind⟩ | ⟨hfull,_⟩
      · have hbad : (2 : ℕ) = 1 := hind.symm.trans hzend
        exact (by omega : False).elim
      · exact hfull

include hbal in
/-- A degree-three vertex with an equal-weight neighbor has exactly two
other neighbors, both leaves of half weight. -/
theorem equal_branch_exactly_two_leaves (hpos : ∀ t, 0 < w t) {v a : V}
    (ha : G.Adj v a) (he : w a = w v) (hdeg : G.degree v = 3) :
    ∃ b c, b ≠ c ∧ a ≠ b ∧ a ≠ c ∧ G.Adj v b ∧ G.Adj v c ∧
      2 * w b = w v ∧ 2 * w c = w v ∧
      (∀ t, G.Adj b t → t = v) ∧ (∀ t, G.Adj c t → t = v) ∧
      ∀ t, G.Adj v t → t = a ∨ t = b ∨ t = c := by
  classical
  have hamem : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr ha
  have hcard : ((G.neighborFinset v).erase a).card = 2 := by
    rw [Finset.card_erase_of_mem hamem,card_neighborFinset_eq_degree,hdeg]
  obtain ⟨b,c,hbc,hset⟩ := Finset.card_eq_two.mp hcard
  have hbmem : b ∈ (G.neighborFinset v).erase a := by rw [hset]; simp
  have hcmem : c ∈ (G.neighborFinset v).erase a := by rw [hset]; simp
  have hb' := Finset.mem_erase.mp hbmem
  have hc' := Finset.mem_erase.mp hcmem
  have hb := (G.mem_neighborFinset v b).mp hb'.2
  have hc := (G.mem_neighborFinset v c).mp hc'.2
  have hcases := equal_neighbor_two_leaves G w hbal hpos ha hb hc (Ne.symm hb'.1)
    (Ne.symm hc'.1) hbc he
  refine ⟨b,c,hbc,Ne.symm hb'.1,Ne.symm hc'.1,hb,hc,hcases.1,hcases.2.1,
    hcases.2.2.1,hcases.2.2.2,?_⟩
  intro t ht
  by_cases hta : t = a
  · exact .inl hta
  · have htmem : t ∈ (G.neighborFinset v).erase a :=
      Finset.mem_erase.mpr ⟨hta,(G.mem_neighborFinset v t).mpr ht⟩
    rw [hset] at htmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at htmem
    exact .inr htmem

include hbal in
/-- With primitive weights, the equal-weight backbone has weight two, its
endpoints are exactly the branch vertices, and every weight-one vertex is a
leaf attached to one of those endpoints. -/
theorem equal_edge_primitive_backbone (hpos : ∀ t, 0 < w t) (hconn : G.Connected)
    {root a : V} (ha : G.Adj root a) (he : w a = w root) (hdeg : 3 ≤ G.degree root)
    (hprimitive : Finset.univ.gcd w = 1) :
    let s := {v | w v = w root}
    let H := G.induce s
    let r : s := ⟨root,rfl⟩
    w root = 2 ∧ ∃ (z : s) (p : H.Walk r z), p.IsPath ∧ r ≠ z ∧
      (∀ x, x ∈ p.support) ∧ (∀ x y, H.Adj x y ↔ p.toSubgraph.Adj x y) ∧
      (∀ v : s, G.degree v.val = 3 ↔ v = r ∨ v = z) ∧
      ∀ x, (w x = 2) ∨ (w x = 1 ∧ ∃ y, G.Adj x y ∧
        (y = root ∨ y = z.val) ∧ ∀ t, G.Adj x t → t = y) := by
  dsimp only
  let s : Set V := {v | w v = w root}
  let H := G.induce s
  let r : s := ⟨root,rfl⟩
  obtain ⟨hroot,hweights⟩ := equal_edge_primitive_weights G w hbal hpos hconn ha he hdeg hprimitive
  obtain ⟨z,p,hpath,hne,hspan,hedges,hbranch⟩ :=
    equal_edge_backbone_branch_iff G w hbal hpos hconn ha he hdeg
  refine ⟨hroot,z,p,hpath,hne,hspan,hedges,hbranch,?_⟩
  intro x
  rcases hweights x with ⟨hx,_⟩ | ⟨hx,y,hxy,hy,honly⟩
  · exact .inl hx
  · right
    refine ⟨hx,y,hxy,?_,honly⟩
    have hys : w y = w root := hy.trans hroot.symm
    let ys : s := ⟨y,hys⟩
    have hcases := equal_edge_induced_degree_cases G w hbal hpos hconn ha he ys
    dsimp only at hcases
    have hydeg : G.degree y = 3 := by
      rcases hcases with ⟨hydeg,_⟩ | ⟨hydeg,_⟩
      · rcases equal_edge_global_cover G w hbal hpos hconn ha he y with
          ⟨_,b,hyb,hb⟩ | ⟨hyhalf,_,_,_,_,_⟩
        · have hbe : w b = w y := hb.trans hys.symm
          have hxye := equal_neighbor_degree_two_all_equal G w hbal hyb hbe hydeg x hxy.symm
          omega
        · have hp := hpos root
          omega
      · exact hydeg
    have hends := (hbranch ys).mp hydeg
    rcases hends with h | h
    · left
      exact congrArg Subtype.val h
    · right
      exact congrArg Subtype.val h

include hbal in
/-- Each branching vertex of a primitive equal-weight case has one
weight-two neighbor and exactly two weight-one leaf neighbors. -/
theorem equal_edge_primitive_branch_neighbors (hpos : ∀ t, 0 < w t) (hconn : G.Connected)
    {root a : V} (ha : G.Adj root a) (he : w a = w root) (hdeg : 3 ≤ G.degree root)
    (hprimitive : Finset.univ.gcd w = 1) {v : V} (hv : w v = w root)
    (hvdeg : G.degree v = 3) :
    ∃ b c d, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj v b ∧ G.Adj v c ∧ G.Adj v d ∧ w b = 2 ∧ w c = 1 ∧ w d = 1 ∧
      (∀ t, G.Adj c t → t = v) ∧ (∀ t, G.Adj d t → t = v) ∧
      ∀ t, G.Adj v t → t = b ∨ t = c ∨ t = d := by
  obtain ⟨hroot,hweights⟩ := equal_edge_primitive_weights G w hbal hpos hconn ha he hdeg hprimitive
  have hv2 : w v = 2 := hv.trans hroot
  rcases hweights v with ⟨_,b,hvb,hb2⟩ | ⟨hv1,_,_,_,_⟩
  · have hbe : w b = w v := hb2.trans hv2.symm
    obtain ⟨c,d,hcd,hbc,hbd,hvc,hvd,hc,hd,hcleaf,hdleaf,hcover⟩ :=
      equal_branch_exactly_two_leaves G w hbal hpos hvb hbe hvdeg
    refine ⟨b,c,d,hbc,hbd,hcd,hvb,hvc,hvd,hb2,?_,?_,hcleaf,hdleaf,hcover⟩ <;> omega
  · omega

include hbal in
/-- A primitive equal-edge branch graph consists of a weight-two spanning
backbone with exactly two weight-one leaves at each endpoint. -/
theorem equal_edge_primitive_graph (hpos : ∀ t, 0 < w t) (hconn : G.Connected)
    {root a : V} (ha : G.Adj root a) (he : w a = w root) (hdeg : 3 ≤ G.degree root)
    (hprimitive : Finset.univ.gcd w = 1) :
    let s := {v | w v = w root}
    let H := G.induce s
    let r : s := ⟨root,rfl⟩
    w root = 2 ∧ ∃ (z : s) (p : H.Walk r z), p.IsPath ∧ r ≠ z ∧
      (∀ x, x ∈ p.support) ∧ (∀ x y, H.Adj x y ↔ p.toSubgraph.Adj x y) ∧
      (∀ v : s, G.degree v.val = 3 ↔ v = r ∨ v = z) ∧
      (∀ x, (w x = 2) ∨ (w x = 1 ∧ ∃ y, G.Adj x y ∧
        (y = root ∨ y = z.val) ∧ ∀ t, G.Adj x t → t = y)) ∧
      ∀ v : s, (v = r ∨ v = z) →
        ∃ b c d, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
          G.Adj v.val b ∧ G.Adj v.val c ∧ G.Adj v.val d ∧
          w b = 2 ∧ w c = 1 ∧ w d = 1 ∧
          (∀ t, G.Adj c t → t = v.val) ∧ (∀ t, G.Adj d t → t = v.val) ∧
          ∀ t, G.Adj v.val t → t = b ∨ t = c ∨ t = d := by
  dsimp only
  let s : Set V := {v | w v = w root}
  let H := G.induce s
  let r : s := ⟨root,rfl⟩
  obtain ⟨hroot,z,p,hpath,hne,hspan,hedges,hbranch,hweights⟩ :=
    equal_edge_primitive_backbone G w hbal hpos hconn ha he hdeg hprimitive
  refine ⟨hroot,z,p,hpath,hne,hspan,hedges,hbranch,hweights,?_⟩
  intro v hv
  exact equal_edge_primitive_branch_neighbors G w hbal hpos hconn ha he hdeg hprimitive
    v.property ((hbranch v).mpr hv)

end ComplexGeometry.IntersectionMatrix
