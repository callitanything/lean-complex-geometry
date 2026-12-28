module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.Connected.Basic

/-!
# Connectedness of a finite union of closed connected sets
-/

@[expose] public noncomputable section

open Function Set SimpleGraph

namespace ComplexGeometry

variable {V X : Type*} (A : V → Set X)

/-- The simple graph joining distinct indices whose sets intersect. -/
def intersectionGraph : SimpleGraph V where
  Adj i j := i ≠ j ∧ (A i ∩ A j).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨Ne.symm h.1,h.2.mono (inter_comm _ _).le⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem no_triple_inter_of_acyclic (ht : (intersectionGraph A).IsAcyclic)
    {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    A i ∩ A j ∩ A k = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have ha : (intersectionGraph A).Adj i j := ⟨hij,x,hx.1.1,hx.1.2⟩
  have hb : (intersectionGraph A).Adj i k := ⟨hik,x,hx.1.1,hx.2⟩
  have hc : (intersectionGraph A).Adj j k := ⟨hjk,x,hx.1.2,hx.2⟩
  exact ht.dist_ne_of_adj hc ha.reachable
    ((dist_eq_one_iff_adj.mpr ha).trans (dist_eq_one_iff_adj.mpr hb).symm)

variable [TopologicalSpace X]

theorem isConnected_iUnion_of_graph (h : (intersectionGraph A).Connected)
    (hc : ∀ i, IsConnected (A i)) : IsConnected (⋃ i, A i) := by
  let := h.nonempty
  apply IsConnected.iUnion_of_reflTransGen hc
  exact fun i j ↦ Relation.ReflTransGen.mono
    (show (intersectionGraph A).Adj ≤ (fun i j ↦ (A i ∩ A j).Nonempty) from fun _ _ he ↦ he.2)
    i j ((reachable_iff_reflTransGen ..).mp (h.preconnected i j))

theorem connected_intersectionGraph [Finite V]
    (hc : ∀ i, IsClosed (A i)) (hn : ∀ i, (A i).Nonempty)
    (h : IsConnected (⋃ i, A i)) : (intersectionGraph A).Connected := by
  obtain ⟨v,_⟩ := nonempty_iUnion.mp h.nonempty
  have : Nonempty V := ⟨v⟩
  refine ⟨?_⟩
  intro i j
  let G := intersectionGraph A
  let R := {k | G.Reachable i k}
  have hi : i ∈ R := Reachable.rfl
  by_contra hj
  have he (T : Set V) : IsClosed (⋃ k ∈ T, A k) :=
    T.toFinite.isClosed_biUnion (fun _ _ ↦ hc _)
  have hm (k : V) {T : Set V} (hk : k ∈ T) :
      ((⋃ l, A l) ∩ (⋃ l ∈ T, A l)).Nonempty :=
    (hn k).mono fun _ hx ↦ ⟨mem_iUnion.mpr ⟨k,hx⟩,mem_iUnion₂.mpr ⟨k,hk,hx⟩⟩
  have hu : (⋃ k, A k) ⊆ (⋃ k ∈ R, A k) ∪ ⋃ k ∈ Rᶜ, A k := by
    intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    by_cases hr : k ∈ R
    · exact Or.inl (mem_iUnion₂.mpr ⟨k,hr,hk⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨k,hr,hk⟩)
  obtain ⟨x,_,hu',hv⟩ := isPreconnected_closed_iff.mp h.isPreconnected _ _
    (he R) (he Rᶜ) hu (hm i hi) (hm j hj)
  obtain ⟨a,ha,hax⟩ := mem_iUnion₂.mp hu'
  obtain ⟨b,hb,hbx⟩ := mem_iUnion₂.mp hv
  have hab : G.Adj a b := ⟨fun e ↦ hb (e ▸ ha),x,hax,hbx⟩
  exact hb (Reachable.trans ha hab.reachable)

end ComplexGeometry
