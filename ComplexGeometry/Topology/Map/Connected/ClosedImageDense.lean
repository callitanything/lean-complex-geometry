module

public import Mathlib.Topology.Connected.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

/-!
# A closed image open over a dense connected subset
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

theorem image_eq_of_open_over_dense {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} (ho : IsOpenMap p) (hc : IsClosedMap p)
    {S : Set X} {Z R : Set Y} (hs : IsClosed S) (hz : S ⊆ p ⁻¹' Z)
    (hd : closure R = Z) (hr : IsPreconnected R)
    (hne : (S ∩ p ⁻¹' R).Nonempty)
    (h : ∀ x ∈ S, p x ∈ R → ∀ᶠ y in 𝓝 x, p y ∈ R → y ∈ S) :
    p '' S = Z := by
  let T : Set R := Subtype.val ⁻¹' (p '' S)
  let : PreconnectedSpace R := Subtype.preconnectedSpace hr
  have hTc : IsClosed T := (hc S hs).preimage continuous_subtypeVal
  have hTo : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨x, hxS, hxy⟩ := hy
    have hxR : p x ∈ R := hxy ▸ y.property
    obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp (h x hxS hxR)
    have hyV : y.val ∈ p '' V := ⟨x, hxV, hxy⟩
    have hn := continuous_subtypeVal.continuousAt.preimage_mem_nhds ((ho V hVo).mem_nhds hyV)
    apply mem_of_superset hn
    intro z hz
    obtain ⟨u, huV, huz⟩ := hz
    exact ⟨u, hV huV (huz ▸ z.property), huz⟩
  have hTn : T.Nonempty := by
    obtain ⟨x, hxS, hxR⟩ := hne
    exact ⟨⟨p x, hxR⟩, ⟨x, hxS, rfl⟩⟩
  have hT : T = univ := (show IsClopen T from ⟨hTc, hTo⟩).eq_univ hTn
  have hR : R ⊆ p '' S := by
    intro y hy
    have : (⟨y, hy⟩ : R) ∈ T := hT ▸ mem_univ _
    exact this
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact hz hx
  · rw [← hd]
    exact closure_minimal hR (hc S hs)

end ComplexGeometry
