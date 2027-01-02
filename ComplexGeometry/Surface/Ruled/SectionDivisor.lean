module

import ComplexGeometry.Manifold.Immersion.EquationRetraction
import ComplexGeometry.Divisor.Hypersurface.Cartier
public import ComplexGeometry.Divisor.DefiningSection.Basic

/-!
# A defining section for the image of a section of a surface over a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
variable {p : M → B} {σ : B → M}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hσ : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ σ) (hr : LeftInverse p σ)

include hp hσ hr

theorem isSmoothHypersurface_of_section [T2Space M] (e : E ≃ₗ[ℂ] ℂ × ℂ) :
    IsSmoothHypersurface ℂ E (range σ) := by
  refine isSmoothHypersurface_of_closedEmbedding e hσ
    (hr.isClosedEmbedding hp.continuous hσ.continuous) fun b ↦ ?_
  have hs := modelDifferential_comp_of_retraction (hσ b) (hp (σ b)) (Eventually.of_forall hr)
  have h : LeftInverse (modelDifferential E ℂ p (σ b)) (modelDifferential ℂ E σ b) :=
    fun z ↦ DFunLike.congr_fun hs z
  exact h.injective

theorem exists_definingSection_of_section [T2Space M] (e : E ≃ₗ[ℂ] ℂ × ℂ) :
    ∃ (L : LineCocycle E M M) (s : L.sections), IsDefiningSection s (range σ) :=
  (isSmoothHypersurface_iff_exists_definingSection e).mp
    (isSmoothHypersurface_of_section hp hσ hr e)

omit [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B] in
/-- The chosen local equation and the base coordinate have independent
differentials at the point of the section. -/
theorem LineCocycle.IsDefiningSection.bijective_pair_section (d : finrank ℂ E = 2)
    {ι : Type*} {L : LineCocycle E M ι} {s : L.sections}
    (hs : IsDefiningSection s (range σ)) (b : B) :
    Bijective ((modelDifferential E ℂ p (σ b)).prod (sectionDifferential s (σ b))) :=
  bijective_pair_of_splitting d (modelDifferential ℂ E σ b) _ _
    (modelDifferential_comp_of_retraction (hσ b) (hp _) (Eventually.of_forall hr))
    ((hs.equation (L.mem_domain (σ b))).modelDifferential_comp (hσ b))
    (hs.transverse _ ((hs.zero_iff _).mpr (mem_range_self b)))

end ComplexGeometry
