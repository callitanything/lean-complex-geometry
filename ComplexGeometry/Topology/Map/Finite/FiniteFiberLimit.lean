module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Limits of continuous lifts through a finite proper map
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

variable {X B A : Type*} [TopologicalSpace X] [TopologicalSpace B]
  {i : B → X} {u : A → B} {x : X} {b : B} {l : Filter A}

/-- A lift of a convergent function eventually lies in any open set
containing the full limiting fiber of a closed map. -/
theorem eventually_mem_of_fiber_subset (hi : IsClosedMap i)
    (h : Tendsto (i ∘ u) l (𝓝 x)) {U : Set B} (ho : IsOpen U) (hu : i ⁻¹' {x} ⊆ U) :
    ∀ᶠ z in l, u z ∈ U := by
  have hx : x ∈ (i '' Uᶜ)ᶜ := by
    rintro ⟨y,hy,rfl⟩
    exact hy (hu rfl)
  filter_upwards [h ((hi _ ho.isClosed_compl).isOpen_compl.mem_nhds hx)] with z hz
  exact of_not_not fun he ↦ hz ⟨u z,he,rfl⟩

theorem tendsto_of_unique_fiber (hi : IsClosedMap i)
    (h : Tendsto (i ∘ u) l (𝓝 x)) (hb : ∀ y, i y = x → y = b) :
    Tendsto u l (𝓝 b) := by
  apply tendsto_nhds.mpr
  intro U hU hu
  exact eventually_mem_of_fiber_subset hi h hU (fun y hy ↦ (hb y hy).symm ▸ hu)

/-- A filter with a basis of connected sets cannot approach two different
points of a finite fiber along a continuous lift. -/
theorem exists_tendsto_of_finite_fiber [T2Space B] [TopologicalSpace A] [l.NeBot]
    (hi : IsProperMap i) (hf : (i ⁻¹' {x}).Finite)
    (hl : ∀ U ∈ l, ∃ V ∈ l, V ⊆ U ∧ IsPreconnected V)
    (hc : ∀ᶠ z in l, ContinuousAt u z) (h : Tendsto (i ∘ u) l (𝓝 x)) :
    ∃ b, i b = x ∧ Tendsto u l (𝓝 b) := by
  have hm : Tendsto i (map u l) (𝓝 x) := by rw [tendsto_map'_iff]; exact h
  obtain ⟨b,hb,hc'⟩ := hi.clusterPt_of_mapClusterPt hm.mapClusterPt
  refine ⟨b,hb,tendsto_nhds.mpr ?_⟩
  intro U hU hu
  obtain ⟨V,W,hV,hW,hfV,hw,hd⟩ :=
    (hf.sdiff (t := {b})).isCompact.separation_of_notMem (x := b) (fun h ↦ h.2 rfl)
  have ht : ∀ᶠ z in l, u z ∈ (U ∩ W) ∪ V := by
    refine eventually_mem_of_fiber_subset hi.isClosedMap h ((hU.inter hW).union hV) ?_
    intro y hy
    by_cases he : y = b
    · exact Or.inl (he.symm ▸ And.intro hu hw)
    · exact Or.inr (hfV ⟨hy,he⟩)
  obtain ⟨D,hD,hs,hd'⟩ := hl _ (hc.and ht)
  have hm' : IsPreconnected (u '' D) :=
    hd'.image u (fun z hz ↦ (hs hz).1.continuousWithinAt)
  have hh : ∃ᶠ z in l, u z ∈ U ∩ W :=
    mapClusterPt_iff_frequently.mp hc' _ ((hU.inter hW).mem_nhds ⟨hu,hw⟩)
  obtain ⟨z,hz,hz'⟩ := (hh.and_eventually (eventually_mem_set.mpr hD)).exists
  have hsub := hm'.subset_left_of_subset_union (hU.inter hW) hV
    (hd.symm.mono_left inter_subset_right) (image_subset_iff.mpr fun _ hz ↦ (hs hz).2)
    ⟨u z,mem_image_of_mem _ hz',hz⟩
  filter_upwards [hD] with y hy
  exact (hsub (mem_image_of_mem _ hy)).1

end ComplexGeometry
