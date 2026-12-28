module

public import ComplexGeometry.Manifold.Immersion.AffineSlice
public import ComplexGeometry.Surface.Inoue.Universal

/-!
# Upper coordinates over an Inoue submanifold
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry.CoverBranches

open RealUpperAffine

variable {T M G : Type*} [TopologicalSpace T] [TopologicalSpace M] [Group G] [MulAction G T]
  {p : T → M} (D : CoverBranches p G) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {S : Set M} [ChartedSpace F S] [IsManifold 𝓘(ℂ,F) ∞ S]
  [SimplyConnectedSpace (p ⁻¹' S)] (h : IsInoueSurface F S)
  {ρ σ : G →* RealUpperAffine} {f g : T → ℂ}

include h

theorem inoue_of_slice :
    let := D.sliceAtlas F S
    let := restrictCoverAction D.quotient S
    IsInoueUniversalCover F (p ⁻¹' S) G := by
  let := D.sliceAtlas F S
  let := restrictCoverAction D.quotient S
  exact h.universalCover (isQuotientCoveringMap_restrict D.quotient S) (D.sliceLocalDiffeomorph F S)

theorem exists_inoueAction :
    ∃ (ρ : G →* RealUpperAffine) (w : T → ℂ), IsInoueAction ρ ∧ D.UpperOn F S ρ w := by
  let := D.sliceAtlas F S
  let := restrictCoverAction D.quotient S
  obtain ⟨ρ,w,hρ,hw⟩ := (D.inoue_of_slice h).exists_upperSection
  let W := Function.extend (Subtype.val : ↥(p ⁻¹' S) → T) w 0
  have he : (fun z : ↥(p ⁻¹' S) ↦ W z.val) = w :=
    funext fun z ↦ Subtype.val_injective.extend_apply w _ z
  refine ⟨ρ,W,hρ,?_, fun z hz ↦ ?_⟩
  · change IsSection F ρ (fun z : ↥(p ⁻¹' S) ↦ W z.val)
    rw [he]
    exact hw.toIsSection
  have h' := hw.pos (⟨z,hz⟩ : ↥(p ⁻¹' S))
  rw [← he] at h'
  exact h'

variable {D}

theorem conjugate_of_upperOn (hr : HasTranslation ρ) (hs : HasTranslation σ)
    (hf : D.UpperOn F S ρ f) (hg : D.UpperOn F S σ g) :
    PositivelyConjugate ρ σ := by
  let := D.sliceAtlas F S
  let := restrictCoverAction D.quotient S
  exact (D.inoue_of_slice h).conjugate_of_upperSections (f := fun z ↦ f z.val)
    (g := fun z ↦ g z.val) hr hs ⟨hf.1,fun z ↦ hf.2 z.val z.property⟩
      ⟨hg.1,fun z ↦ hg.2 z.val z.property⟩

theorem zero_of_linear_section (hr : HasExpansion ρ)
    (hf : D.SectionOn F S ((rebase 0 0).comp ρ) f) {z : T} (hz : p z ∈ S) : f z = 0 := by
  let := D.sliceAtlas F S
  let := restrictCoverAction D.quotient S
  refine (D.inoue_of_slice h).eq_zero_of_slope hr (f := fun z ↦ f z.val)
    (IsSection.holomorphic hf) (fun g x ↦ ?_) ⟨z,hz⟩
  change f (g • x.val) = _
  rw [hf.equivariant g (show p x.val ∈ S from x.property)]
  simp [act]

omit h in
theorem upper_of_nonneg (ht : HasTranslation ρ) (hf : D.SectionOn F S ρ f)
    (hi : ∀ z, p z ∈ S → 0 ≤ (f z).im) : D.UpperOn F S ρ f := by
  let := D.sliceAtlas F S
  let := restrictCoverAction D.quotient S
  let := D.sliceManifold F S
  have hu := IsSection.upper_of_nonneg (f := fun z : ↥(p ⁻¹' S) ↦ f z.val) hf ht
    (fun z ↦ hi z.val z.property)
  exact ⟨hf,fun z hz ↦ hu.pos ⟨z,hz⟩⟩

end ComplexGeometry.CoverBranches
