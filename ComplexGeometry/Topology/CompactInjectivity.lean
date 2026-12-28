module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Compactness.Compact

/-!
# Injectivity of a local homeomorphism near a compact subset
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  {p : X → Y} (hp : IsLocalHomeomorph p)

include hp

theorem injOn_open_of_compact_localHomeomorph {K : Set X}
    (hk : IsCompact K) (hi : InjOn p K) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ InjOn p U := by
  let S : Set (X × X) := {q | p q.1 ≠ p q.2 ∨
    ∃ V : Set X, IsOpen V ∧ q.1 ∈ V ∧ q.2 ∈ V ∧ InjOn p V}
  have hS : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro ⟨x, y⟩ hxy
    rcases hxy with hne | ⟨V, hV, hx, hy, hinj⟩
    · have hopen : IsOpen {q : X × X | p q.1 ≠ p q.2} :=
        (isClosed_eq (hp.continuous.comp continuous_fst) (hp.continuous.comp continuous_snd)).isOpen_compl
      exact mem_of_superset (hopen.mem_nhds hne) (fun q hq ↦ Or.inl hq)
    · exact mem_of_superset ((hV.prod hV).mem_nhds ⟨hx, hy⟩)
        (fun q hq ↦ Or.inr ⟨V, hV, hq.1, hq.2, hinj⟩)
  have hK : K ×ˢ K ⊆ S := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases he : p x = p y
    · have hxy : x = y := hi hx hy he
      subst y
      obtain ⟨e, hx, he⟩ := hp x
      exact Or.inr ⟨e.source, e.open_source, hx, hx, fun a ha b hb h ↦
        e.injOn ha hb (by simpa only [← he] using h)⟩
    · exact Or.inl he
  obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ := generalized_tube_lemma hk hk hS hK
  refine ⟨U ∩ V, hU.inter hV, fun x hx ↦ ⟨hKU hx, hKV hx⟩, ?_⟩
  intro x hx y hy hxy
  have hh := hUV (show (x, y) ∈ U ×ˢ V from ⟨hx.1, hy.2⟩)
  rcases hh with hne | ⟨W, hW, hxW, hyW, hWInj⟩
  · exact (hne hxy).elim
  · exact hWInj hxW hyW hxy

end ComplexGeometry
