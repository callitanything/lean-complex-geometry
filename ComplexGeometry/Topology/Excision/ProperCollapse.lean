module

public import ComplexGeometry.Topology.PointReplacement.PointCollapse
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Closed and proper projection of a compact subset to one point
-/

@[expose] public noncomputable section

open Function Filter Set Topology TopologicalSpace
open scoped Topology

namespace ComplexGeometry

theorem continuousAt_through_closed_map {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y} {g : Y → Z} {y : Y}
    (hf : IsClosedMap f) (hs : Surjective f)
    (hg : ∀ x, f x = y → ContinuousAt (g ∘ f) x) : ContinuousAt g y := by
  intro V hV
  have h : ∀ᶠ z in 𝓝 y, ∀ x ∈ f ⁻¹' {z}, g (f x) ∈ V := by
    apply hf.eventually_nhds_fiber
    intro x hx
    have hx' : f x = y := hx
    exact (hg x hx').preimage_mem_nhds (by rwa [comp_apply,hx'])
  change g ⁻¹' V ∈ 𝓝 y
  filter_upwards [h] with z hz
  obtain ⟨x,rfl⟩ := hs z
  exact hz x rfl

theorem t2Space_of_proper_surjective {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsProperMap f) (hs : Surjective f) : T2Space Y := by
  have he : Prod.map f f '' diagonal X = diagonal Y := by
    ext ⟨a,b⟩
    constructor
    · rintro ⟨⟨x,y⟩,h,he⟩
      rw [← he]
      exact congrArg f (show x = y from h)
    · intro h
      have : a = b := h
      subst b
      obtain ⟨x,rfl⟩ := hs a
      exact ⟨(x,x),rfl,rfl⟩
  exact t2_iff_isClosed_diagonal.mpr (he ▸ (hf.prodMap hf).isClosedMap _ isClosed_diagonal)

namespace PointCollapse

variable {X : Type*} [TopologicalSpace X] {S : Set X} (a : S)

theorem isClosedMap_project (hS : IsClosed S) : IsClosedMap (project a) := by
  intro A hA
  rw [← (isQuotientMap a).isCoinducing.isClosed_preimage]
  by_cases h : ∃ x ∈ A, x ∈ S
  · obtain ⟨x,hx,hxs⟩ := h
    have he : project a ⁻¹' (project a '' A) = A ∪ S := by
      ext y
      constructor
      · rintro ⟨z,hz,he⟩
        rcases (project_eq_project a).mp he with rfl|hh
        · exact .inl hz
        · exact .inr hh.2
      · rintro (hy|hy)
        · exact ⟨y,hy,rfl⟩
        · exact ⟨x,hx,(project_eq_project a).mpr (.inr ⟨hxs,hy⟩)⟩
    rw [he]
    exact hA.union hS
  · have he : project a ⁻¹' (project a '' A) = A := by
      refine Subset.antisymm ?_ (subset_preimage_image _ _)
      rintro y ⟨z,hz,he⟩
      rcases (project_eq_project a).mp he with rfl|hh
      · exact hz
      · exact (h ⟨z,hz,hh.1⟩).elim
    rwa [he]

theorem isProperMap_project [T2Space X] (hS : IsCompact S) : IsProperMap (project a) := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨continuous_project a,isClosedMap_project a hS.isClosed,fun y ↦ ?_⟩
  by_cases hy : y = centre a
  · rwa [hy,fibre_centre]
  · rw [fibre_ne_centre a hy]
    exact isCompact_singleton

theorem t2Space [T2Space X] (hS : IsCompact S) : T2Space (PointCollapse a) :=
  t2Space_of_proper_surjective (isProperMap_project a hS) (surjective_project a)

theorem continuousAt_rep (hS : IsClosed S) {y : PointCollapse a} (hy : y ≠ centre a) :
    ContinuousAt rep y := by
  apply continuousAt_through_closed_map (isClosedMap_project a hS) (surjective_project a)
  intro x hx
  have hm : x ∈ Sᶜ := fun he ↦ hy (hx.symm.trans (project_of_mem a he))
  exact continuousAt_id.congr_of_eventuallyEq
    (show rep ∘ project a =ᶠ[𝓝 x] id from
      (hS.isOpen_compl.eventually_mem hm).mono fun _ h ↦ rep_project a h)

def away (hS : IsClosed S) : OpenPartialHomeomorph (PointCollapse a) X where
  toFun := rep
  invFun := project a
  source := {centre a}ᶜ
  target := Sᶜ
  map_source' := fun _ h ↦ mt (rep_mem a).mp h
  map_target' := fun _ h ↦ mt (project_eq_centre a).mp h
  left_inv' := fun _ _ ↦ project_rep a _
  right_inv' := fun _ h ↦ rep_project a h
  open_source := by
    have hc : IsClosed ({centre a} : Set (PointCollapse a)) := by
      rw [← (isQuotientMap a).isCoinducing.isClosed_preimage,fibre_centre]
      exact hS
    exact hc.isOpen_compl
  open_target := hS.isOpen_compl
  continuousOn_toFun := fun _ h ↦ (continuousAt_rep a hS h).continuousWithinAt
  continuousOn_invFun := (continuous_project a).continuousOn

instance [CompactSpace X] : CompactSpace (PointCollapse a) :=
  (surjective_project a).compactSpace (continuous_project a)

instance [ConnectedSpace X] : ConnectedSpace (PointCollapse a) :=
  (surjective_project a).connectedSpace (continuous_project a)

end PointCollapse

end ComplexGeometry
