module

import ComplexGeometry.Algebra.IntersectionMatrix.EqualBackbone
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-! # Counting vertices of an equal-weight branch graph -/

@[expose] public noncomputable section

open Function SimpleGraph
open scoped Classical
namespace ComplexGeometry.IntersectionMatrix

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ)
  (hbal : ∀ v, 2 * w v = ∑ u, if G.Adj v u then w u else 0)

include hbal in
/-- The graph has four more vertices than its equal-weight backbone. -/
theorem equal_edge_primitive_card (hpos : ∀ t, 0 < w t) (hconn : G.Connected)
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
      (∀ v : s, (v = r ∨ v = z) →
        ∃ b c d, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
          G.Adj v.val b ∧ G.Adj v.val c ∧ G.Adj v.val d ∧
          w b = 2 ∧ w c = 1 ∧ w d = 1 ∧
          (∀ t, G.Adj c t → t = v.val) ∧ (∀ t, G.Adj d t → t = v.val) ∧
          ∀ t, G.Adj v.val t → t = b ∨ t = c ∨ t = d) ∧
      Fintype.card V = p.length + 5 := by
  classical
  dsimp only
  let s : Set V := {v | w v = w root}
  let H := G.induce s
  let r : s := ⟨root,rfl⟩
  obtain ⟨hroot,z,p,hpath,hne,hspan,hedges,hbranch,hweights,hends⟩ :=
    equal_edge_primitive_graph G w hbal hpos hconn ha he hdeg hprimitive
  have hrz : root ≠ z.val := by
    intro h
    apply hne
    exact Subtype.ext h
  obtain ⟨b,c,d,hbc,hbd,hcd,hrb,hrc,hrd,hwb,hwc,hwd,hcleaf,hdleaf,hcoverR⟩ :=
    hends r (.inl rfl)
  obtain ⟨b',c',d',hbc',hbd',hcd',hzb,hzc,hzd,hwb',hwc',hwd',hc'leaf,hd'leaf,hcoverZ⟩ :=
    hends z (.inr rfl)
  have hcross {x : V} (hx : x = c ∨ x = d) (hy : x = c' ∨ x = d') : False := by
    have hxroot : ∀ t, G.Adj x t → t = root := by rcases hx with rfl | rfl <;> assumption
    have hxz : G.Adj x z.val := by
      rcases hy with rfl | rfl
      · exact hzc.symm
      · exact hzd.symm
    exact hrz (hxroot _ hxz).symm
  let S : Finset V := (Set.toFinite s).toFinset
  let T : Finset V := {c,d}
  let U : Finset V := {c',d'}
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hxS : x ∈ s := by simpa [S,s] using hx
    have hx2 : w x = 2 := hxS.trans hroot
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> omega
  have hSU : Disjoint S U := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hxS : x ∈ s := by simpa [S,s] using hx
    have hx2 : w x = 2 := hxS.trans hroot
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> omega
  have hTU : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hx
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hy
    exact hcross hx hy
  have huniv : (Finset.univ : Finset V) = S ∪ T ∪ U := by
    ext x
    simp only [Finset.mem_univ,Finset.mem_union,true_iff]
    rcases hweights x with hx | ⟨hx,y,hxy,hy,honly⟩
    · left; left
      have hxS : x ∈ s := hx.trans hroot.symm
      simpa [S,s] using hxS
    · rcases hy with hy | hy
      · have h := hcoverR x (by simpa [hy,r] using hxy.symm)
        rcases h with h | h | h
        · rw [h,hwb] at hx; omega
        · left; right; simp [T,h]
        · left; right; simp [T,h]
      · have h := hcoverZ x (by simpa [hy] using hxy.symm)
        rcases h with h | h | h
        · rw [h,hwb'] at hx; omega
        · right; simp [U,h]
        · right; simp [U,h]
  have hS : S.card = Fintype.card s := Set.Finite.card_toFinset (Set.toFinite s)
  have hT : T.card = 2 := by simp [T,hcd]
  have hU : U.card = 2 := by simp [U,hcd']
  have hspine : Fintype.card s = p.length + 1 := by
    have h : p.support.toFinset = Finset.univ := by ext x; simp [hspan x]
    have hc := List.toFinset_card_of_nodup hpath.support_nodup
    rw [h,Finset.card_univ,p.length_support] at hc
    exact hc
  refine ⟨hroot,z,p,hpath,hne,hspan,hedges,hbranch,hweights,hends,?_⟩
  rw [← Finset.card_univ, huniv,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hSU,hTU⟩),
    Finset.card_union_of_disjoint hST,hS,hT,hU,hspine]

end ComplexGeometry.IntersectionMatrix
