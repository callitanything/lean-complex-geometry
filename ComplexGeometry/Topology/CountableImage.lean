module

public import Mathlib.Topology.Bases

/-!
# Localizing a countability statement

In a second countable space the points at which a map has locally
countable image contribute only countably many values.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

variable {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  {f : X → Y} {S : Set X}

/-- A local countability test on an arbitrary subset. -/
theorem countable_image_of_locally
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, (f '' (S ∩ U)).Countable) :
    (f '' S).Countable := by
  classical
  choose! U hU hcount using h
  obtain ⟨t, htS, htc, hcover⟩ := countable_cover_nhdsWithin
    (fun x hx ↦ nhdsWithin_le_nhds (hU x hx))
  have hsub : f '' S ⊆ ⋃ x ∈ t, f '' (S ∩ U x) := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion₂.mpr ⟨z, hz, x, ⟨hx, hxz⟩, rfl⟩
  exact (htc.biUnion (fun x hx ↦ hcount x (htS hx))).mono hsub

/-- Remove all portions with locally countable image. -/
theorem exists_everywhere_uncountable_image (h : ¬ (f '' S).Countable) :
    ∃ T ⊆ S, T.Nonempty ∧ ∀ x ∈ T, ∀ U ∈ 𝓝 x, ¬ (f '' (T ∩ U)).Countable := by
  classical
  let B : Set X := {x | x ∈ S ∧ ∃ U ∈ 𝓝 x, (f '' (S ∩ U)).Countable}
  have hB : (f '' B).Countable := countable_image_of_locally (fun x hx ↦ by
    obtain ⟨U, hU, hc⟩ := hx.2
    exact ⟨U, hU, hc.mono (image_mono (inter_subset_inter_left U (fun _ hz ↦ hz.1)))⟩)
  let T : Set X := S \ B
  have hT : T.Nonempty := by
    by_contra hempty
    apply h
    apply hB.mono
    rintro y ⟨x, hx, rfl⟩
    have hxB : x ∈ B := by
      by_contra hxB
      exact hempty ⟨x, hx, hxB⟩
    exact ⟨x, hxB, rfl⟩
  refine ⟨T, sdiff_subset, hT, ?_⟩
  intro x hx U hU hcount
  have hSU : (f '' (S ∩ U)).Countable := by
    apply (hcount.union hB).mono
    rintro y ⟨z, ⟨hzS, hzU⟩, rfl⟩
    by_cases hzB : z ∈ B
    · exact Or.inr ⟨z, hzB, rfl⟩
    · exact Or.inl ⟨z, ⟨⟨hzS, hzB⟩, hzU⟩, rfl⟩
  exact hx.2 ⟨hx.1, U, hU, hSU⟩

end ComplexGeometry
