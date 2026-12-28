module

public import Mathlib.Topology.DiscreteSubset

/-!
# Discrete images of loci on which a closed map is locally constant
-/

public section

open Filter Set
open scoped Topology

namespace ComplexGeometry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {S : Set X}

/-- The local condition is imposed at all points of the source.
In particular, the closure of the locus may be larger than the locus. -/
theorem closed_discrete_image_of_eventually_eq (hf : IsClosedMap f)
    (hs : ∀ x, ∀ᶠ z in 𝓝 x, z ∈ S → f z = f x) :
    IsClosed (f '' S) ∧ IsDiscrete (f '' S) := by
  have h (y : Y) : ∃ U ∈ 𝓝 y, IsOpen U ∧ ∀ t ∈ U, t ∈ f '' S → t = y := by
    let V := interior {x | x ∈ S → f x = y}
    have ho : IsOpen (f '' Vᶜ)ᶜ := (hf _ isOpen_interior.isClosed_compl).isOpen_compl
    have hy : y ∈ (f '' Vᶜ)ᶜ := by
      rintro ⟨x,hx,he⟩
      apply hx
      exact mem_interior_iff_mem_nhds.mpr (by rw [← he]; exact hs x)
    refine ⟨_,ho.mem_nhds hy,ho,?_⟩
    rintro _ ht ⟨x,hx,rfl⟩
    have hx' : x ∈ V := of_not_not fun hn ↦ ht ⟨x,hn,rfl⟩
    exact interior_subset hx' hx
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨U,hu,_,he⟩ := h y
    exact mem_of_superset hu fun z hz hs' ↦ hy (he z hz hs' ▸ hs')
  · apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro y hy
    obtain ⟨U,hu,ho,he⟩ := h y
    exact ⟨U,ho,Subset.antisymm (fun z hz ↦ he z hz.1 hz.2)
      (singleton_subset_iff.mpr ⟨mem_of_mem_nhds hu,hy⟩)⟩

end ComplexGeometry
