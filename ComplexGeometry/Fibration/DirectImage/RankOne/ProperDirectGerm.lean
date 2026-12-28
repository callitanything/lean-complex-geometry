module

public import ComplexGeometry.Fibration.DirectImage.RankOne.GenericSection
import ComplexGeometry.Fibration.DirectImage.Frame.DirectGerm
import ComplexGeometry.Sheaf.Coherent.Grauert
public import Mathlib.Topology.DiscreteSubset

/-!
# A nonzero germ at an exceptional value

Finite generation comes from the proper mapping theorem. The
sections at neighbouring regular values need not agree on overlaps.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E F ι : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {L : LineCocycle E M ι} {b : B} {U : Opens B} {c : ℂ → M}

theorem exists_nonzero_tube_germ_of_proper [T2Space M] [T2Space B]
    (hpr : IsProperMap p)
    (hr : ∀ᶠ a in 𝓝[≠] b, ∃ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      regularFibreSectionDimension e hp L a hd = 1) :
    ∃ U : Opens B, b ∈ U ∧ ∃ s : L.sectionsOn (fibreTube hp.continuous U),
      ∀ V : Opens B, ∀ j : V ≤ U, b ∈ V →
        L.restrictSections (fibreTube_mono hp.continuous j) s ≠ 0 := by
  exact exists_nonzero_tube_germ_of_finiteType hp (L.isFiniteType_directImage hp hpr)
    (frequently_tube_section_of_punctured_rank_one e hp hpr hr)

theorem surjective_of_generic_rank_one [T1Space B] (hpr : IsProperMap p)
    (hr : ∀ᶠ a in Filter.codiscrete B, ∃ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      regularFibreSectionDimension e hp L a hd = 1) : Surjective p := by
  intro b
  have hrb := hr.filter_mono (nhdsNE_le_codiscrete b)
  have hf := frequently_tube_section_of_punctured_rank_one e hp hpr hrb
  have hmem : ∃ᶠ a in 𝓝 b, a ∈ range p := by
    apply hf.mono
    intro a ha
    obtain ⟨W, haW, s, x, hxa, hs⟩ := ha
    exact ⟨x.val, hxa⟩
  exact hmem.mem_of_closed hpr.isClosedMap.isClosed_range

end ComplexGeometry.LineCocycle
