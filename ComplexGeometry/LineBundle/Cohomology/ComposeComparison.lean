module

public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.LineBundle.Pullback.Basic

/-!
# Composing the comparisons with pullback of a line bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E F : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]
  {G : Type*} {Z : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [TopologicalSpace Z] [ChartedSpace G Z]
  {p : X → Y} {g : Y → Z} {ι : Type*} (L : LineCocycle G Z ι)

theorem exists_cohomologyEquiv_comp
    (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,G) ∞ g) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    (he : ∃ e : ∀ q : ℕ, L.cohomology q ≃ₗ[ℂ] (L.pullback hg).cohomology q,
        ∀ x : L.cohomology 0,
          (L.pullback hg).cohomologyZero (e 0 x) = L.pullbackSections hg (L.cohomologyZero x))
    (hf : ∃ e : ∀ q : ℕ, (L.pullback hg).cohomology q ≃ₗ[ℂ] ((L.pullback hg).pullback hp).cohomology q,
        ∀ x : (L.pullback hg).cohomology 0,
          ((L.pullback hg).pullback hp).cohomologyZero (e 0 x) =
            (L.pullback hg).pullbackSections hp ((L.pullback hg).cohomologyZero x)) :
    ∃ e : ∀ q : ℕ, L.cohomology q ≃ₗ[ℂ] (L.pullback (hg.comp hp)).cohomology q,
      ∀ x : L.cohomology 0,
        (L.pullback (hg.comp hp)).cohomologyZero (e 0 x) = L.pullbackSections (hg.comp hp) (L.cohomologyZero x) := by
  obtain ⟨e,he⟩ := he
  obtain ⟨f,hf⟩ := hf
  refine ⟨fun q ↦ (e q).trans (f q),fun x ↦ ?_⟩
  change ((L.pullback hg).pullback hp).cohomologyZero (f 0 (e 0 x)) = _
  rw [hf,he]
  rfl

end ComplexGeometry.LineCocycle
