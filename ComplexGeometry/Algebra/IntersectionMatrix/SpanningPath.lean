module

import ComplexGeometry.Algebra.IntersectionMatrix.BalancedClassification
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-! # Spanning paths in finite graphs of degree at most two -/

@[expose] public noncomputable section

open Function SimpleGraph
open scoped Classical
namespace ComplexGeometry.IntersectionMatrix

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A finite connected graph of maximum degree two with a leaf has a simple
spanning path from that leaf to another leaf. -/
theorem exists_spanning_path_of_degree_le_two (hconn : G.Connected)
    (hdegree : ∀ v, G.degree v ≤ 2) (root : V) (hroot : G.degree root = 1) :
    ∃ (z : V) (p : G.Walk root z), p.IsPath ∧ root ≠ z ∧ G.degree z = 1 ∧
      (∀ x, x ∈ p.support) ∧ ∀ x y, G.Adj x y ↔ p.toSubgraph.Adj x y := by
  classical
  have hpos : 0 < G.degree root := by omega
  obtain ⟨u,hu⟩ := (G.degree_pos_iff_exists_adj root).mp hpos
  let : Nontrivial V := ⟨⟨root,u,hu.ne⟩⟩
  have hacyc : G.IsAcyclic := by
    intro v p hp
    have hs := cycle_spans_of_degree_le_two G hconn hdegree p hp root
    have hsub := p.toSubgraph.neighborSet_subset root
    have hle := Set.ncard_le_ncard hsub (Set.toFinite (G.neighborSet root))
    rw [G.ncard_neighborSet, hroot, hp.ncard_neighborSet_toSubgraph_eq_two hs] at hle
    omega
  have ht : G.IsTree := ⟨hconn,hacyc⟩
  obtain ⟨a,b,hab,ha,hb⟩ := ht.exists_ne_and_degree_eq_one
  obtain ⟨z,hz,hzdeg⟩ : ∃ z, root ≠ z ∧ G.degree z = 1 := by
    by_cases h : root = a
    · exact ⟨b,by simpa [h] using hab,hb⟩
    · exact ⟨a,h,ha⟩
  obtain ⟨p,hp⟩ := hconn.exists_isPath root z
  have hnon : ¬p.Nil := by
    intro hn
    exact hz hn.eq
  have hclosure (y : V) (hy : y ∈ p.toSubgraph.verts) (t : V) (hyt : G.Adj y t) :
      p.toSubgraph.Adj y t := by
   have heq : p.toSubgraph.neighborSet y = G.neighborSet y := by
     apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset y)
     rw [G.ncard_neighborSet]
     by_cases hyr : y = root
     · subst y
       rw [hroot, hp.neighborSet_toSubgraph_startpoint hnon, Set.ncard_singleton]
     · by_cases hyz : y = z
       · subst y
         rw [hzdeg, hp.neighborSet_toSubgraph_endpoint hnon, Set.ncard_singleton]
       · have hys := p.mem_verts_toSubgraph.mp hy
         obtain ⟨i,hi,hil⟩ := Walk.mem_support_iff_exists_getVert.mp hys
         have hi0 : i ≠ 0 := by
           intro h
           subst i
           simp only [Walk.getVert_zero] at hi
           exact hyr hi.symm
         have hilt : i < p.length := by
           by_contra hn
           have he : i = p.length := by omega
           rw [he, Walk.getVert_length] at hi
           exact hyz hi.symm
         have hcard := hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hilt
         rw [hi] at hcard
         rw [hcard]
         exact hdegree y
   have : t ∈ p.toSubgraph.neighborSet y := by rw [heq]; exact hyt
   exact this
  have hspan (x : V) : x ∈ p.support := by
    apply p.mem_verts_toSubgraph.mp
    exact (hconn.preconnected root x).mem_subgraphVerts hclosure p.start_mem_verts_toSubgraph
  refine ⟨z,p,hp,hz,hzdeg,hspan,?_⟩
  intro x y
  constructor
  · exact hclosure x (p.mem_verts_toSubgraph.mpr (hspan x)) y
  · exact p.toSubgraph.adj_sub

end ComplexGeometry.IntersectionMatrix
