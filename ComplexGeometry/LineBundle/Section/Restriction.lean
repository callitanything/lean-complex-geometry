module

public import ComplexGeometry.LineBundle.Pullback.Basic

/-!
# Sections of a line bundle on opens

All frames and all preferred indices come from the ambient bundle.
Restriction of the stored coefficient therefore needs no multiplier.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (L : LineCocycle E M ι)
  {U V W : Opens M}

/-- The presentation on an open subset, using the original index type. -/
abbrev restrict (U : Opens M) : LineCocycle E U ι :=
  L.pullback (contMDiff_subtypeVal (U := U))

/-- Sections on an open, without a choice of an ambient extension. -/
abbrev sectionsOn (U : Opens M) : Submodule ℂ (U → ℂ) := (L.restrict U).sections

/-- Restrict a global section. -/
def toOpen (U : Opens M) : L.sections →ₗ[ℂ] L.sectionsOn U :=
  L.pullbackSections contMDiff_subtypeVal

/-- Restrict between two opens of the same manifold. -/
def restrictSections (h : U ≤ V) : L.sectionsOn V →ₗ[ℂ] L.sectionsOn U :=
  (L.restrict V).pullbackSections (contMDiff_inclusion h)

@[simp]
theorem toOpen_apply (U : Opens M) (s : L.sections) (x : U) :
    (L.toOpen U s).val x = s.val x.val := by
  rfl

@[simp]
theorem restrictSections_apply (h : U ≤ V) (s : L.sectionsOn V) (x : U) :
    (L.restrictSections h s).val x = s.val (Opens.inclusion h x) := by
  rfl

theorem restrictSections_refl (s : L.sectionsOn U) :
    L.restrictSections le_rfl s = s := by
  rfl

theorem restrictSections_trans (h : U ≤ V) (k : V ≤ W) (s : L.sectionsOn W) :
    L.restrictSections h (L.restrictSections k s) = L.restrictSections (h.trans k) s := by
  rfl

theorem restrictSections_toOpen (h : U ≤ V) (s : L.sections) :
    L.restrictSections h (L.toOpen V s) = L.toOpen U s := by
  rfl

theorem mem_sections_of_locally {s : M → ℂ}
    (h : ∀ x : M, ∃ U : Opens M, x ∈ U ∧ s ∘ (Subtype.val : U → M) ∈ L.sectionsOn U) :
    s ∈ L.sections := by
  apply L.mem_sections_iff_at_index.mpr
  intro x
  obtain ⟨U, hx, hf⟩ := h x
  let u : U := ⟨x, hx⟩
  have hu := ((L.restrict U).mem_sections_iff_at_index.mp hf) u
  have hu' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ ((L.coeff s (L.indexAt x)) ∘ Subtype.val) u := hu
  exact contMDiffAt_subtype_iff.mp hu'

theorem mem_sectionsOn_of_locally {s : U → ℂ}
    (h : ∀ x : U, ∃ (V : Opens M) (_ : x.val ∈ V) (i : V ≤ U),
      s ∘ Opens.inclusion i ∈ L.sectionsOn V) :
    s ∈ L.sectionsOn U := by
  apply (L.restrict U).mem_sections_iff_at_index.mpr
  intro x
  obtain ⟨V, hx, hVU, hf⟩ := h x
  let y : V := ⟨x.val, hx⟩
  have hy := ((L.restrict V).mem_sections_iff_at_index.mp hf) y
  have he : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞
      (((L.restrict U).coeff s ((L.restrict U).indexAt x)) ∘ Opens.inclusion hVU) y := hy
  have hi := (contDiffWithinAt_localInvariantProp (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ)) ∞).liftPropAt_iff_comp_inclusion hVU
    ((L.restrict U).coeff s ((L.restrict U).indexAt x)) y
  exact hi.mpr he

end ComplexGeometry.LineCocycle
