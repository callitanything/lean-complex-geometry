module

public import ComplexGeometry.LineBundle.Section.Trivial
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Holomorphic descent of sections of a pulled-back line

In preferred frames the pullback of an arbitrary line bundle acts by
composition. Existence of holomorphic local sections suffices to detect
regularity downstairs. The model dimensions can differ.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (L : LineCocycle E M ι)
  {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace F X] {f : X → M}
  (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f)

theorem pullback_mem_iff_of_localSections
    (hl : ∀ y, ∃ u : M → X, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ u y ∧ f ∘ u =ᶠ[𝓝 y] id) (s : M → ℂ) :
    s ∘ f ∈ (L.pullback hf).sections ↔ s ∈ L.sections := by
  constructor
  · intro h
    apply L.mem_sections_iff_at_index.mpr
    intro y
    obtain ⟨u, hu, he⟩ := hl y
    have hy : f (u y) = y := Filter.EventuallyEq.eq_of_nhds he
    let i := L.indexAt y
    have hx : u y ∈ (L.pullback hf).domain i := by
      change f (u y) ∈ L.domain i
      rw [hy]
      exact L.mem_domain y
    have hr := ((L.pullback hf).mem_sections_iff.mp h i (u y) hx).contMDiffAt
      (((L.pullback hf).domain i).isOpen.mem_nhds hx)
    apply (hr.comp y hu).congr_of_eventuallyEq
    filter_upwards [he] with z hz
    change f (u z) = z at hz
    change L.coeff s i z = L.coeff s i (f (u z))
    rw [hz]
  · exact L.pullback_mem hf

theorem existsUnique_descent_of_localSections
    (hl : ∀ y, ∃ u : M → X, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ u y ∧ f ∘ u =ᶠ[𝓝 y] id)
    (t : (L.pullback hf).sections) :
    (∃! s : L.sections, L.pullbackSections hf s = t) ↔
      ∀ x y, f x = f y → t.val x = t.val y := by
  classical
  have hsurj : Surjective f := by
    intro y
    obtain ⟨u, hu, he⟩ := hl y
    exact ⟨u y, Filter.EventuallyEq.eq_of_nhds he⟩
  constructor
  · rintro ⟨s, he, _⟩ x y hxy
    have hh := congrArg Subtype.val he
    change s.val ∘ f = t.val at hh
    rw [← congrFun hh x, ← congrFun hh y]
    change s.val (f x) = s.val (f y)
    rw [hxy]
  · intro hinv
    have hsurj' := hsurj
    choose r hr using hsurj
    let v : M → ℂ := fun y ↦ t.val (r y)
    have he : v ∘ f = t.val := by
      funext x
      exact hinv (r (f x)) x (hr (f x))
    have hv : v ∈ L.sections := (L.pullback_mem_iff_of_localSections hf hl v).mp (he ▸ t.property)
    refine ⟨⟨v, hv⟩, ?_, ?_⟩
    · apply Subtype.ext
      exact he
    · intro s hs
      apply (L.pullbackSections_injective hf hsurj')
      exact hs.trans (Subtype.ext he).symm

variable {π : X → M} (hπ : IsLocalDiffeomorph 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ π)
  (hs : Surjective π)

include hs in
theorem pullback_mem_iff (s : M → ℂ) :
    s ∘ π ∈ (L.pullback hπ.contMDiff).sections ↔ s ∈ L.sections := by
  apply L.pullback_mem_iff_of_localSections hπ.contMDiff
  intro y
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨(hπ x).localInverse, (hπ x).contMDiffAt_localInverse,
    (hπ x).localInverse_eventuallyEq_right⟩

include hs in
theorem existsUnique_descent (t : (L.pullback hπ.contMDiff).sections) :
    (∃! s : L.sections, L.pullbackSections hπ.contMDiff s = t) ↔
      ∀ x y, π x = π y → t.val x = t.val y := by
  apply L.existsUnique_descent_of_localSections hπ.contMDiff
  intro y
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨(hπ x).localInverse, (hπ x).contMDiffAt_localInverse,
    (hπ x).localInverse_eventuallyEq_right⟩

include hs in
theorem isTrivial_of_invariant_frame (t : (L.pullback hπ.contMDiff).sections)
    (ht : ∀ x, t.val x ≠ 0) (h : ∀ x y, π x = π y → t.val x = t.val y) :
    L.IsTrivial := by
  obtain ⟨s, he, _⟩ := (L.existsUnique_descent hπ hs t).mpr h
  refine ⟨s, ?_⟩
  intro y hy
  obtain ⟨x, rfl⟩ := hs y
  apply ht x
  have hx := congrFun (congrArg Subtype.val he) x
  change s.val (π x) = t.val x at hx
  rw [← hx, hy]

end ComplexGeometry.LineCocycle
