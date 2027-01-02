module

import ComplexGeometry.Fibration.DirectImage.RankOne.GenericSection
import ComplexGeometry.Fibration.DirectImage.Frame.DirectGerm
import ComplexGeometry.Sheaf.Coherent.Grauert
public import Mathlib.Topology.DiscreteSubset
import ComplexGeometry.Fibration.Connected.GeneralFibers
public import ComplexGeometry.Fibration.DirectImage.Frame.RegularFiberDimension
public import ComplexGeometry.Fibration.Tube.Filling.TubeFrame

/-!
# A nonzero germ at an exceptional value

Finite generation comes from the proper mapping theorem. The
sections at neighboring regular values need not agree on overlaps.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

section Germ

variable {E F ι : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {L : LineCocycle E M ι} {b : B} {U : Opens B} {c : ℂ → M}

include e in
theorem exists_nonzero_tube_germ_of_proper [T2Space M] [T2Space B]
    (hpr : IsProperMap p)
    (hr : ∀ᶠ a in 𝓝[≠] b, ∃ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      regularFiberSectionDimension hp L a hd = 1) :
    ∃ U : Opens B, b ∈ U ∧ ∃ s : L.sectionsOn (fiberTube hp.continuous U),
      ∀ V : Opens B, ∀ j : V ≤ U, b ∈ V →
        L.restrictSections (fiberTube_mono hp.continuous j) s ≠ 0 := by
  exact exists_nonzero_tube_germ_of_finiteType hp (L.isFiniteType_directImage hp hpr)
    (frequently_tube_section_of_punctured_rank_one e hp hpr hr)

end Germ

section Surjectivity

variable {E M B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) {L : LineCocycle E M ι}

/-- A closed map to a complex curve is surjective if the regular fibers have section
dimension one outside a closed discrete set. -/
theorem surjective_of_generic_rank_one (hc : IsClosedMap p)
    (hr : ∀ᶠ a in Filter.codiscrete B, ∃ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      regularFiberSectionDimension hp L a hd = 1) : Surjective p := by
  apply surjective_of_codiscrete_fibers hc
  filter_upwards [hr] with a ha
  obtain ⟨hd, hdim⟩ := ha
  by_contra hn
  have hempty : ∀ x, p x ≠ a := fun x hx ↦ hn ⟨x, hx⟩
  rw [regularFiberSectionDimension_eq_zero_of_isEmpty hp L a hd hempty] at hdim
  omega

end Surjectivity

end ComplexGeometry.LineCocycle
