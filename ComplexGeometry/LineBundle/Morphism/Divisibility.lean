module

public import ComplexGeometry.LineBundle.Morphism.Iso
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Divisibility of sections of possibly different lines

For sections with dense nonvanishing loci this is comparison of
effective Cartier divisors. The factor is a holomorphic map between
the lines, and it is unique when the source section has dense support.
-/

@[expose] public section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {ν : Type*} {N : LineCocycle E M ν}
  {s : L.sections} {t : K.sections} {u : N.sections}

/-- The first section divides the second by a holomorphic section of the Hom line. -/
def DividesSection (s : L.sections) (t : K.sections) : Prop :=
  ∃ a : L.Hom K, a.mapSections s = t

theorem DividesSection.refl (s : L.sections) : DividesSection s s := by
  refine ⟨Hom.identity L, ?_⟩
  apply Subtype.ext
  funext x
  simp [Hom.mapSections_apply]

theorem DividesSection.trans (h : DividesSection s t) (k : DividesSection t u) :
    DividesSection s u := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := k
  refine ⟨b.comp a, ?_⟩
  apply Subtype.ext
  funext x
  have h₁ := congrFun (congrArg Subtype.val ha) x
  have h₂ := congrFun (congrArg Subtype.val hb) x
  simp only [Hom.mapSections_apply] at h₁ h₂ ⊢
  rw [Hom.comp_apply, mul_assoc, h₁, h₂]

theorem eq_hom_of_mapSections_eq (hs : Dense {x | s.val x ≠ 0})
    {a b : L.Hom K} (he : a.mapSections s = b.mapSections s) : a = b := by
  apply (L.homLine K).eq_of_dense hs
  intro x hx
  have hh := congrFun (congrArg Subtype.val he) x
  simp only [Hom.mapSections_apply] at hh
  exact mul_right_cancel₀ hx hh

/-- A comparison in both directions gives an actual line isomorphism matching the sections. -/
theorem DividesSection.exists_iso (h : DividesSection s t) (k : DividesSection t s)
    (hs : Dense {x | s.val x ≠ 0}) : ∃ e : L.Iso K, e.sectionsEquiv s = t := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := k
  have hh : (b.comp a).mapSections s = (Hom.identity L).mapSections s := by
    apply Subtype.ext
    funext x
    have h₁ := congrFun (congrArg Subtype.val ha) x
    have h₂ := congrFun (congrArg Subtype.val hb) x
    simp only [Hom.mapSections_apply] at h₁ h₂ ⊢
    rw [Hom.comp_apply, mul_assoc, h₁, h₂, Hom.identity_apply, one_mul]
  have hid := eq_hom_of_mapSections_eq hs hh
  have ha0 : ∀ x, a.val x ≠ 0 := by
    intro x hx
    have he := congrFun (congrArg Subtype.val hid) x
    simp only [Hom.comp_apply, Hom.identity_apply, hx, mul_zero] at he
    exact zero_ne_one he
  refine ⟨⟨a, ha0⟩, ?_⟩
  exact ha

theorem DividesSection.pullback (h : DividesSection s t)
    {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace X] [ChartedSpace F X] {p : X → M}
    (hp : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ p) :
    DividesSection (L.pullbackSections hp s) (K.pullbackSections hp t) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a.pullback hp, ?_⟩
  apply Subtype.ext
  funext x
  have hh := congrFun (congrArg Subtype.val ha) (p x)
  simpa [Hom.mapSections_apply, Hom.pullback, pullbackSections_apply] using hh

end ComplexGeometry.LineCocycle
