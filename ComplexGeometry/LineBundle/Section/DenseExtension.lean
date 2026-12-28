module

public import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.LineBundle.Section.Restriction

/-!
# Extending sections from a dense set

Local extensions agree on overlaps by continuity in fixed frames.
This criterion also handles quotients of sections across their zero sets.
-/

public section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (L : LineCocycle E M ι) {K : LineCocycle E M κ}
  {D : Set M} {f : M → ℂ}

/-- Uniqueness of a section on an open from dense ambient data. -/
theorem eqOn_of_dense_sectionsOn (hD : Dense D) {U V : Opens M}
    (s : L.sectionsOn U) (t : L.sectionsOn V)
    (hs : ∀ x : U, x.val ∈ D → s.val x = f x.val)
    (ht : ∀ x : V, x.val ∈ D → t.val x = f x.val)
    {x : M} (hu : x ∈ U) (hv : x ∈ V) :
    s.val ⟨x, hu⟩ = t.val ⟨x, hv⟩ := by
  let W : Opens M := U ⊓ V
  let s' : (L.restrict W).sections := L.restrictSections (inf_le_left : W ≤ U) s
  let t' : (L.restrict W).sections := L.restrictSections (inf_le_right : W ≤ V) t
  have hd : Dense ((Subtype.val : W → M) ⁻¹' D) :=
    hD.preimage W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  have he : s' = t' := eq_of_dense hd (by
    intro y hy
    change s.val ⟨y.val, y.property.1⟩ = t.val ⟨y.val, y.property.2⟩
    exact (hs ⟨y.val, y.property.1⟩ hy).trans (ht ⟨y.val, y.property.2⟩ hy).symm)
  exact congrFun (congrArg Subtype.val he) ⟨x, hu, hv⟩

/-- An extension exists globally as soon as it exists locally. -/
theorem existsUnique_section_of_dense_local (hD : Dense D)
    (h : ∀ x : M, ∃ (U : Opens M) (_ : x ∈ U) (s : L.sectionsOn U),
      ∀ y : U, y.val ∈ D → s.val y = f y.val) :
    ∃! s : L.sections, EqOn s.val f D := by
  classical
  choose U hx s hs using h
  let g : M → ℂ := fun x ↦ (s x).val ⟨x, hx x⟩
  have hg : g ∈ L.sections := by
    apply L.mem_sections_of_locally
    intro x
    refine ⟨U x, hx x, ?_⟩
    have he : g ∘ (Subtype.val : U x → M) = (s x).val := by
      funext y
      exact L.eqOn_of_dense_sectionsOn hD (s y.val) (s x) (hs y.val) (hs x) (hx y.val) y.property
    rw [he]
    exact (s x).property
  refine ⟨⟨g, hg⟩, ?_, ?_⟩
  · intro x hxD
    exact hs x ⟨x, hx x⟩ hxD
  · intro t ht
    apply eq_of_dense hD
    intro x hxD
    exact (ht hxD).trans (hs x ⟨x, hx x⟩ hxD).symm

end ComplexGeometry.LineCocycle
