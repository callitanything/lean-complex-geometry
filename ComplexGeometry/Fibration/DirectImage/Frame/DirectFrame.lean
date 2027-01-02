module

import ComplexGeometry.LineBundle.Sheaf.FrameCoverIso
public import ComplexGeometry.Fibration.DirectImage.App
public import ComplexGeometry.Fibration.Tube.Filling.TubeFrame
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame

/-!
# A local basis criterion for direct image lines

Work with sections on tubes and scalars on the base. In particular,
a section generating the direct image may have zeros on the total space.
-/

@[expose] public noncomputable section

open CategoryTheory Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {M B : Type} {E D ι κ : Type*}
  [TopologicalSpace B] [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D B]
  [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  {A : LineCocycle D B ι} {K : LineCocycle E M κ} {U V : Opens B}

/-- The image of one free generator on every subopen. -/
def IsDirectFrame (s : K.sectionsOn (fiberTube hp.continuous U)) : Prop :=
  ∀ ⦃V : Opens B⦄ (i : V ≤ U),
    Bijective (fun g : HolomorphicFunction D V ↦
      holomorphicPullback (contMDiff_tubeProjection hp V) g •
        K.restrictSections (fiberTube_mono hp.continuous i) s)

theorem isDirectFrame_iff_isFrame (s : K.sectionsOn (fiberTube hp.continuous U)) :
    IsDirectFrame hp s ↔
      HolomorphicModule.IsFrame ((holomorphicPushforward hp).obj K.moduleSheaf) (U := U) s :=
  Iff.rfl

theorem IsDirectFrame.restrict {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p}
    {s : K.sectionsOn (fiberTube hp.continuous U)} (h : IsDirectFrame hp s) (i : V ≤ U) :
    IsDirectFrame hp (K.restrictSections (fiberTube_mono hp.continuous i) s) :=
  ((isDirectFrame_iff_isFrame hp s).mp h).restrict i

theorem isDirectFrame_directApp
    (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj K.moduleSheaf)
    {s : A.sectionsOn U} (hs : ∀ b, s.val b ≠ 0) :
    IsDirectFrame hp (directApp hp φ.hom U s) := by
  intro V i
  have hV : ∀ b, (A.restrictSections i s).val b ≠ 0 := fun b ↦ hs (Opens.inclusion i b)
  let G := (A.restrict V).frameEquiv (A.restrictSections i s) hV
  have h := (bijective_directApp_of_iso hp φ V).comp G.bijective
  convert h using 1
  funext g
  symm
  change directApp hp φ.hom V (g • A.restrictSections i s) = _
  rw [directApp_smul, restrict_directApp]

variable (K)

/-- A direct image is a line on the base exactly when there are local
tube generators, unique up to multiplication by units. -/
theorem exists_directImageLine_iff :
    (∃ A : LineCocycle D B B, Nonempty (A.moduleSheaf ≅ (holomorphicPushforward hp).obj K.moduleSheaf)) ↔
      ∀ b : B, ∃ (U : Opens B), b ∈ U ∧ ∃ s : K.sectionsOn (fiberTube hp.continuous U),
        IsDirectFrame hp s := by
  constructor
  · rintro ⟨A, ⟨φ⟩⟩ b
    exact ⟨A.domain (A.indexAt b), A.mem_domain b, _,
      isDirectFrame_directApp hp φ (A.localFrame_ne_zero le_rfl)⟩
  · intro h
    apply HolomorphicModule.exists_line_of_local_frames
    intro b
    obtain ⟨U, hb, s, hs⟩ := h b
    exact ⟨U, hb, s, (isDirectFrame_iff_isFrame hp s).mp hs⟩

end ComplexGeometry.LineCocycle
