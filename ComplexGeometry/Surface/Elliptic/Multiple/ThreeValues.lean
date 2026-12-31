module
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberList
import Mathlib.Data.List.Perm.Basic

/-! # Three multiple-fiber values and their ordered multiplicities -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry

private theorem exists_distinct_preimages_of_three_perm {α β : Type*} (W : α → β)
    (L : List α) (u v w : β) (hN : L.Nodup) (hP : (L.map W).Perm [u,v,w]) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ L.Perm [a,b,c] ∧
      W a = u ∧ W b = v ∧ W c = w := by
  have hr : [u,v,w].Perm (L.map W) := hP.symm
  have hh : Relation.Comp (fun x y ↦ x = List.map W y) List.Perm [u,v,w] L :=
    (congrFun (congrFun (List.eq_map_comp_perm W) [u,v,w]) L).mpr hr
  obtain ⟨M,hM,hperm⟩ := hh
  have hlen : M.length = 3 := by
    have h := congrArg List.length hM
    simpa using h.symm
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hlen
  have hn : ([a,b,c] : List α).Nodup := hperm.nodup_iff.mpr hN
  have ha : a ≠ b ∧ a ≠ c := by
    have ha := (List.nodup_cons.mp hn).1
    simpa using ha
  have hb : b ≠ c := by
    have hb := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
    simpa using hb
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hM
  exact ⟨a,b,c,ha.1,ha.2,hb,hperm.symm,hM.1.symm,hM.2.1.symm,hM.2.2.symm⟩

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [Nontrivial B] {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] (hs : Surjective p)

open scoped Classical in
/-- A three-entry multiplicity list determines three distinct values and all remaining multiplicities. -/
theorem exists_three_multiple_values_of_perm (u v w : ℕ)
    (hperm : (multipleFiberList hp hs).Perm [u,v,w]) :
    ∃ a b c : B, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ y, fiberMultiplicity hp hs y =
        if y = a then u else if y = b then v else if y = c then w else 1 := by
  let L : List B := (finite_multipleFiberValues hp hs).toFinset.toList
  have hN : L.Nodup := Finset.nodup_toList _
  have hP : (L.map (fiberMultiplicity hp hs)).Perm [u,v,w] := hperm
  obtain ⟨a,b,c,hab,hac,hbc,hlist,ha,hb,hc⟩ :=
    exists_distinct_preimages_of_three_perm (fiberMultiplicity hp hs) L u v w hN hP
  have hcover : ∀ x ∈ multipleFiberValues hp hs, x = a ∨ x = b ∨ x = c := by
    intro x hx
    have hxL : x ∈ L := by simpa [L] using hx
    have hh := hlist.mem_iff.mp hxL
    simpa using hh
  refine ⟨a,b,c,hab,hac,hbc,?_⟩
  intro y
  by_cases hyA : y = a
  · subst y
    simp [ha]
  by_cases hyB : y = b
  · subst y
    simp [hab.symm,hb]
  by_cases hyC : y = c
  · subst y
    simp [hac.symm,hbc.symm,hc]
  have hnot : y ∉ multipleFiberValues hp hs := by
    intro hy
    rcases hcover y hy with h | h | h
    · exact hyA h
    · exact hyB h
    · exact hyC h
  have hle : ¬ 1 < fiberMultiplicity hp hs y := hnot
  have hpos := fiberMultiplicity_pos hp hs y
  have heq : fiberMultiplicity hp hs y = 1 := by omega
  simp [hyA,hyB,hyC,heq]
end ComplexGeometry
