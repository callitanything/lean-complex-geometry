module

import ComplexGeometry.Surface.Inoue.Upper.Period.RegularBetti
public import ComplexGeometry.Surface.Inoue.Upper.Family.Patch
import ComplexGeometry.Manifold.Open.OpenInclusion
import ComplexGeometry.Surface.Inoue.Upper.Family.FamilyOpen
import ComplexGeometry.Surface.Inoue.Upper.Family.PatchRestriction

/-!
# Fibers over a single open covering presentation
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.UpperPatch

variable {B X E I : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X] {C : ModelWithCorners ℂ E I}
  {π : C(X,B)} (P : UpperPatch C π)

theorem isPathConnected_fiber {b : B} (hb : b ∈ P.base) : IsPathConnected (π ⁻¹' {b}) := by
  let c : P.base := ⟨b,hb⟩
  have he : Subtype.val '' (P.toBase ⁻¹' {c}) = π ⁻¹' {b} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact congrArg Subtype.val (show P.toBase y = c from hy)
    intro hx
    change π x = b at hx
    exact ⟨⟨x, show π x ∈ P.base from hx.symm ▸ hb⟩, Subtype.ext hx, rfl⟩
  rw [← he]
  exact (P.isUpperFamilyCover.isLocallyUpperFamily.isPathConnected_fiber c).image
    (continuous_subtypeVal (p := fun x ↦ x ∈ P.region))

/-- A section through each point of a patch is defined on its whole
base, by fixing the coordinates of one lift of the point. -/
theorem exists_section_through (x : X) (hx : π x ∈ P.base) :
    ∃ s : P.base → X, ContMDiff 𝓘(ℂ) C ∞ s ∧ s ⟨π x,hx⟩ = x ∧ π ∘ s = Subtype.val := by
  obtain ⟨⟨z,b⟩,rfl⟩ := P.onto x hx
  refine ⟨fun c ↦ P.p (z,c), P.chart.contMDiff.comp
    (contMDiff_const.prodMk contMDiff_id), ?_, funext fun c ↦ P.over (z,c)⟩
  exact congrArg (fun c ↦ P.p (z,c)) (Subtype.ext (P.over (z,b)))

theorem surjective_mfderiv [IsManifold C ∞ X] [IsManifold 𝓘(ℂ) ∞ B]
    (hπ : ContMDiff C 𝓘(ℂ) ∞ π) (x : X) (hx : π x ∈ P.base) :
    Surjective (mfderiv C 𝓘(ℂ) π x) := by
  obtain ⟨s,hd,hs,he⟩ := P.exists_section_through x hx
  let b : P.base := ⟨π x,hx⟩
  have h : Surjective (mfderiv 𝓘(ℂ) 𝓘(ℂ) (π ∘ s) b) := by
    rw [he]
    exact ((isLocalDiffeomorph_openVal 𝓘(ℂ) P.base b).mfderivToContinuousLinearEquiv
      (by simp)).surjective
  rw [mfderiv_comp b ((hπ _).mdifferentiableAt (by simp)) ((hd _).mdifferentiableAt
    (by simp))] at h
  have h' : Surjective (mfderiv C 𝓘(ℂ) π (s b)) := fun v ↦ by
    obtain ⟨w,hw⟩ := h v
    exact ⟨mfderiv 𝓘(ℂ) C s b w,hw⟩
  rwa [show s b = x from hs] at h'

end ComplexGeometry.UpperPatch
