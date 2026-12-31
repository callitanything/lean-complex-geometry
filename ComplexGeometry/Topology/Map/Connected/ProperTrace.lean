module

public import ComplexGeometry.Topology.Connectedness.ConnectedTrace
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# Connected fibers across a closed exceptional set

The map need not be open. Assume its inverse image of the good set is
dense in the source and the good set has connected trace in the target.
This allows exceptional fibers of larger dimension.
-/

public section

open Function Set
open scoped Topology

namespace ComplexGeometry

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] {p : X → B}
  {U : Set B}

theorem isConnected_preimage_of_closedMap (hp : IsClosedMap p) (hu : IsConnected U)
    (hc : ∀ b ∈ U, IsConnected (p ⁻¹' {b})) : IsConnected (p ⁻¹' U) := by
  refine ⟨?_,isPreconnected_closed_iff.mpr ?_⟩
  · obtain ⟨b,hb⟩ := hu.nonempty
    obtain ⟨x,hx⟩ := (hc b hb).nonempty
    exact ⟨x,show p x ∈ U from hx ▸ hb⟩
  rintro A C hA hC hcover ⟨x,hx,hA'⟩ ⟨y,hy,hC'⟩
  have hv : U ⊆ p '' A ∪ p '' C := by
    intro b hb
    obtain ⟨z,hz⟩ := (hc b hb).nonempty
    rcases hcover (show p z ∈ U from hz ▸ hb) with ha | hc'
    · exact .inl ⟨z,ha,hz⟩
    · exact .inr ⟨z,hc',hz⟩
  obtain ⟨b,hb,⟨u,hu',hu''⟩,⟨v,hv',hv''⟩⟩ :=
    isPreconnected_closed_iff.mp hu.isPreconnected _ _ (hp _ hA) (hp _ hC) hv
      ⟨p x,hx,x,hA',rfl⟩ ⟨p y,hy,y,hC',rfl⟩
  have ht : p ⁻¹' {b} ⊆ p ⁻¹' U := preimage_mono (singleton_subset_iff.mpr hb)
  obtain ⟨z,hz,ha,hc'⟩ := isPreconnected_closed_iff.mp (hc b hb).isPreconnected A C
    hA hC (ht.trans hcover) ⟨u,hu'',hu'⟩ ⟨v,hv'',hv'⟩
  exact ⟨z,ht hz,ha,hc'⟩

theorem isPreconnected_of_arbitrarily_small_connected [T2Space X] {K : Set X}
    (hk : IsCompact K) (h : ∀ V, IsOpen V → K ⊆ V →
      ∃ D, IsConnected D ∧ K ⊆ D ∧ D ⊆ V) : IsPreconnected K := by
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hk.isClosed).mpr
  intro A C ha hc hs hd
  have hka := hk.inter_right ha
  have hkc := hk.inter_right hc
  have hdis : Disjoint (K ∩ A) (K ∩ C) := hd.mono inter_subset_right inter_subset_right
  obtain ⟨U,V,hU,hV,hu,hv,hUV⟩ :=
    (show SeparatedNhds (K ∩ A) (K ∩ C) from
      .of_isCompact_isCompact_isClosed hka hkc hkc.isClosed hdis)
  have ht : K ⊆ U ∪ V := fun z hz ↦
    (hs hz).imp (fun h ↦ hu ⟨hz,h⟩) (fun h ↦ hv ⟨hz,h⟩)
  obtain ⟨D,hD,hkD,hdV⟩ := h _ (hU.union hV) ht
  by_contra! hn
  obtain ⟨a,haK,ha'⟩ := not_subset.mp hn.1
  obtain ⟨c,hcK,hc'⟩ := not_subset.mp hn.2
  obtain ⟨_,_,hz,hz'⟩ := hD.isPreconnected U V hU hV hdV
    ⟨c,hkD hcK,hu ⟨hcK,(hs hcK).resolve_right hc'⟩⟩
    ⟨a,hkD haK,hv ⟨haK,(hs haK).resolve_left ha'⟩⟩
  exact disjoint_left.mp hUV hz hz'

theorem isConnected_fiber_of_trace [T2Space X] (hp : IsProperMap p) (hs : Surjective p)
    (hu : HasConnectedTrace U) (hd : Dense (p ⁻¹' U))
    (hc : ∀ b ∈ U, IsPreconnected (p ⁻¹' {b})) (b : B) : IsConnected (p ⁻¹' {b}) := by
  have hn (y : B) : (p ⁻¹' {y}).Nonempty := hs y
  refine ⟨hn b, isPreconnected_of_arbitrarily_small_connected
    (hp.isCompact_preimage isCompact_singleton) ?_⟩
  intro V hV hsv
  have hb : b ∈ (p '' Vᶜ)ᶜ := by
    rintro ⟨x,hx,hxb⟩
    exact hx (hsv hxb)
  obtain ⟨W,hW,hbW,hw,ht⟩ :=
    hu b _ ((hp.isClosedMap _ hV.isClosed_compl).isOpen_compl.mem_nhds hb)
  have he : IsConnected (W ∩ U) := by
    have hh := ht.isConnected.image Subtype.val continuous_subtypeVal.continuousOn
    simpa only [image_preimage_eq_inter_range,Subtype.range_val] using hh
  have hi := isConnected_preimage_of_closedMap hp.isClosedMap he
    (fun y hy ↦ ⟨hn y,hc y hy.2⟩)
  refine ⟨p ⁻¹' W,hi.subset_closure (preimage_mono inter_subset_left) ?_,
    preimage_mono (singleton_subset_iff.mpr hbW),?_⟩
  · exact fun x hx ↦ (hW.preimage hp.continuous).inter_closure ⟨hx,hd x⟩
  · intro x hx
    exact of_not_not fun hn' ↦ hw hx ⟨x,hn',rfl⟩

end ComplexGeometry
