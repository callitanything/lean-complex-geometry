module

public import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# Propagation of local containment on a relatively open connected set
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X : Type*} [TopologicalSpace X] {T S A : Set X}

/-- Local containment propagates along a connected relatively open subset.
If it never holds, the complement is dense there. -/
theorem subset_or_closure_diff_of_local_alternative (hc : IsPreconnected T) (hs : T ⊆ S)
    (ht : ∀ x ∈ T, ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ T)
    (h : ∀ x ∈ T, (∀ᶠ y in 𝓝 x, y ∈ S → y ∈ A) ∨
      (∀ᶠ y in 𝓝 x, y ∈ S → ∃ᶠ z in 𝓝 y, z ∈ S ∧ z ∉ A)) :
    T ⊆ A ∨ closure (T \ A) = closure T := by
  let P : Set X := interior {y | y ∈ S → y ∈ A}
  let Q : Set X := interior {y | y ∈ S → ∃ᶠ z in 𝓝 y, z ∈ S ∧ z ∉ A}
  have hcover : T ⊆ P ∪ Q := by
    intro x hx
    rcases h x hx with hp | hq
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr hp)
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr hq)
  have hdis : T ∩ (P ∩ Q) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hp : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ A := mem_interior_iff_mem_nhds.mp hx.2.1
    have hq : ∃ᶠ z in 𝓝 x, z ∈ S ∧ z ∉ A := (interior_subset hx.2.2) (hs hx.1)
    obtain ⟨y, ⟨hyS, hyA⟩, hp⟩ := (hq.and_eventually hp).exists
    exact hyA (hp hyS)
  rcases (isPreconnected_iff_subset_of_disjoint.mp hc) P Q isOpen_interior isOpen_interior
      hcover hdis with hp | hq
  · left
    intro x hx
    exact (interior_subset (hp hx)) (hs hx)
  · right
    apply Set.Subset.antisymm (closure_mono Set.sdiff_subset)
    apply closure_minimal _ isClosed_closure
    intro x hx
    apply mem_closure_iff_frequently.mpr
    have hf : ∃ᶠ y in 𝓝 x, y ∈ S ∧ y ∉ A := (interior_subset (hq hx)) (hs hx)
    apply (hf.and_eventually (ht x hx)).mono
    rintro y ⟨⟨hyS, hyA⟩, hyT⟩
    exact ⟨hyT hyS, hyA⟩

end ComplexGeometry
