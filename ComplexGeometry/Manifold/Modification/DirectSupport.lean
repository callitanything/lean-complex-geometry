module

public import ComplexGeometry.Manifold.Modification.FiniteCenterModification
import ComplexGeometry.Sheaf.Coherent.Grauert
import ComplexGeometry.Sheaf.Support.SupportGerm
import ComplexGeometry.LineBundle.Frame.LocalFrame
public import ComplexGeometry.Fibration.Tube.Filling.TubeFrame
public import ComplexGeometry.LineBundle.Section.Restriction

/-!
# Nonzero germs of the direct image of a line under a modification
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsModificationOffFinite

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X Y : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {p : X → Y} (hp : IsModificationOffFinite E p) {ι : Type*} (L : LineCocycle E X ι)

/-- A section near a fiber that remains nonzero on every smaller tube.
The point may be in the center and no nonvanishing on its fiber is asserted. -/
theorem exists_nonzero_tube_section (b : Y) :
    ∃ U : Opens Y, b ∈ U ∧ ∃ s : L.sectionsOn (fiberTube hp.holomorphic.continuous U),
      ∀ V : Opens Y, ∀ j : V ≤ U, b ∈ V →
        L.restrictSections (fiberTube_mono hp.holomorphic.continuous j) s ≠ 0 := by
  let N := (holomorphicPushforward hp.holomorphic).obj L.moduleSheaf
  have hs : b ∈ Oka.Grauert.moduleSupport N := by
    rintro ⟨V,hbV,hV⟩
    obtain ⟨S,σ,_,_,hr,hl,hd⟩ := hp.inverse
    obtain ⟨x,hx⟩ := hp.surjective b
    obtain ⟨_,⟨z,hz,rfl⟩,hv⟩ := hd.exists_mem_open
      (V.isOpen.preimage hp.holomorphic.continuous) ⟨x,show p x ∈ V by rwa [hx]⟩
    let D := L.domain (L.indexAt (σ z))
    let W : Opens Y := V ⊓ ⟨(p '' (D : Set X)ᶜ)ᶜ,
      (hp.proper.isClosedMap _ D.isOpen.isClosed_compl).isOpen_compl⟩
    have hW : p (σ z) ∈ W := by
      refine ⟨hv, ?_⟩
      rintro ⟨w,hw,he⟩
      rw [hr _ hz] at he
      have hw' := hl w (he.symm ▸ hz)
      rw [he] at hw'
      exact hw (hw' ▸ L.mem_domain (σ z) : w ∈ D)
    have hD : fiberTube hp.holomorphic.continuous W ≤ D := by
      intro w hw
      by_contra hn
      exact (show p w ∈ W from hw).2 ⟨w,hn,rfl⟩
    have he : L.localFrame hD = 0 := hV (inf_le_left : W ≤ V) _
    exact L.localFrame_ne_zero hD ⟨σ z,hW⟩
      (congrArg (fun s : L.sectionsOn (fiberTube hp.holomorphic.continuous W) ↦
        s.val ⟨σ z,hW⟩) he)
  obtain ⟨U,hb,s,h⟩ := (HolomorphicModule.mem_moduleSupport_iff N
    (L.isFiniteType_directImage hp.holomorphic hp.proper) b).mp hs
  exact ⟨U,hb,s,fun V j hv ↦ h V j hv⟩

end ComplexGeometry.IsModificationOffFinite
