module

public import Mathlib.Topology.Connected.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Connectedness from a fiber contained in a preconnected subset
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}

theorem preconnectedSpace_of_preconnected_superset_fiber [PreconnectedSpace Y]
    (ho : IsOpenMap p) (hc : IsClosedMap p) (y : Y)
    {s : Set X} (hy : p ⁻¹' {y} ⊆ s) (hs : IsPreconnected s) : PreconnectedSpace X := by
  apply preconnectedSpace_iff_clopen.mpr
  intro t ht
  by_contra h
  push Not at h
  have htn : t.Nonempty := h.1
  have hcn : tᶜ.Nonempty := Set.nonempty_compl.mpr h.2
  have hti : p '' t = univ :=
    (show IsClopen (p '' t) from ⟨hc t ht.1, ho t ht.2⟩).eq_univ (htn.image p)
  have hci : p '' tᶜ = univ :=
    (show IsClopen (p '' tᶜ) from ⟨hc _ ht.2.isClosed_compl, ho _ ht.1.isOpen_compl⟩).eq_univ
      (hcn.image p)
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ t, p a = y := by
    have : y ∈ p '' t := hti ▸ mem_univ y
    exact this
  obtain ⟨b, hb, hby⟩ : ∃ b ∈ tᶜ, p b = y := by
    have : y ∈ p '' tᶜ := hci ▸ mem_univ y
    exact this
  have hsub := (isPreconnected_iff_subset_of_disjoint.mp hs) t tᶜ ht.2 ht.1.isOpen_compl
    (by intro z hz; exact em (z ∈ t)) (by simp)
  rcases hsub with hsub | hsub
  · exact hb (hsub (hy (by simpa using hby)))
  · exact (hsub (hy (by simpa using hay))) ha

end ComplexGeometry
