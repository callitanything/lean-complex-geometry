module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Properness of open maps with compact connected fibres
-/

public section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

/-- A relatively compact neighbourhood of one fibre traps all nearby
fibres. They meet its interior by openness and avoid its boundary by
compactness. Connectedness prevents escape to the exterior. -/
theorem isProperMap_of_open_compact_connected_fibres {X Y : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {p : X → Y} (hp : Continuous p) (ho : IsOpenMap p)
    (hk : ∀ y, IsCompact (p ⁻¹' {y})) (hc : ∀ y, IsConnected (p ⁻¹' {y})) :
    IsProperMap p := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hp,?_,hk⟩
  intro S hS
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hs : p ⁻¹' {y} ⊆ Sᶜ := fun x hx h ↦ hy ⟨x,h,hx⟩
  obtain ⟨K,hK,hint,hsub⟩ := exists_compact_between (hk y) hS.isOpen_compl hs
  have h₁ : y ∈ p '' interior K := by
    obtain ⟨x,hx⟩ := (hc y).nonempty
    exact ⟨x,hint hx,hx⟩
  have h₂ : y ∈ (p '' (K \ interior K))ᶜ :=
    fun ⟨x,hx,he⟩ ↦ hx.2 (hint he)
  have hclosed : IsClosed (p '' (K \ interior K)) := ((hK.diff isOpen_interior).image hp).isClosed
  filter_upwards [(ho _ isOpen_interior).mem_nhds h₁,hclosed.isOpen_compl.mem_nhds h₂]
    with z hz hz'
  rintro ⟨x,hx,hxz⟩
  have hcover : p ⁻¹' {z} ⊆ interior K ∪ Kᶜ := by
    intro w hw
    exact or_iff_not_imp_left.mpr fun h h' ↦ hz' ⟨w,⟨h',h⟩,hw⟩
  obtain ⟨v,hv,hvz⟩ := hz
  obtain ⟨w,_,hw,hw'⟩ := (hc z).isPreconnected _ _ isOpen_interior hK.isClosed.isOpen_compl
    hcover ⟨v,hvz,hv⟩ ⟨x,hxz,fun h ↦ hsub h hx⟩
  exact hw' (interior_subset hw)

end ComplexGeometry
