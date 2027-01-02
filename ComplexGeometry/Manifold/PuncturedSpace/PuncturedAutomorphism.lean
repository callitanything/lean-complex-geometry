module

import ComplexGeometry.Manifold.PuncturedSpace.PuncturedProjection
import ComplexGeometry.Analysis.PuncturedSpace.Punctured
import ComplexGeometry.Manifold.Canonical.Descent.QuotientOrder
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.GDelta.MetrizableSpace
public import TauCeti.Geometry.Manifold.Instances.NonzeroVectors

/-!
# Extending automorphisms of the punctured model

In complex dimension at least two, every holomorphic deck transformation
of a punctured vector space covering extends to a biholomorphism fixing zero.
-/

public section

open Function Set Module TauCeti
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
  [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
private theorem exists_punctured_representative {f : {x : E // x ≠ 0} → {x : E // x ≠ 0}}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f) (hs : Surjective f) :
    ∃ A : E → E, DifferentiableOn ℂ A {0}ᶜ ∧ MapsTo A {0}ᶜ {0}ᶜ ∧
      ∀ x : {x : E // x ≠ 0}, A x.val = (f x).val := by
  obtain ⟨u, hu, _, he⟩ := exists_punctured_projection hf hs
  refine ⟨Subtype.val ∘ u, ?_, fun _ _ ↦ (u _).property, fun x ↦ congrArg Subtype.val (he x)⟩
  exact (contMDiffOn_iff_contDiffOn.mp
    (contMDiff_val_nonZero.comp_contMDiffOn hu.contMDiffOn)).differentiableOn (by simp)

theorem exists_extension_punctured_automorphism (hE : 2 ≤ finrank ℂ E)
    (g : {x : E // x ≠ 0} ≃ₜ {x : E // x ≠ 0})
    (hg : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ g)
    (hi : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ g.symm) :
    ∃ A : E ≃ₜ E, Differentiable ℂ A ∧ Differentiable ℂ A.symm ∧ A 0 = 0 ∧
      ∀ x : {x : E // x ≠ 0}, A x.val = (g x).val := by
  obtain ⟨u, hu, hmu, heu⟩ := exists_punctured_representative hg g.surjective
  obtain ⟨v, hv, hmv, hev⟩ := exists_punctured_representative hi g.symm.surjective
  have he : InvOn v u {0}ᶜ {0}ᶜ := by
    constructor
    · intro x hx
      rw [show u x = _ from heu ⟨x, hx⟩, hev, g.symm_apply_apply]
    · intro x hx
      rw [show v x = _ from hev ⟨x, hx⟩, heu, g.apply_symm_apply]
  obtain ⟨A, ⟨ha, hb, hz, hAe, _⟩, _⟩ := existsUnique_biholomorph_of_punctured
    hE hE hu hv hmu hmv he
  exact ⟨⟨A, ha.continuous, hb.continuous⟩, ha, hb, hz, fun x ↦ (hAe x.property).trans (heu x)⟩

theorem exists_extension_punctured_deck {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
    {p : {x : E // x ≠ 0} → Y} (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p)
    (hE : 2 ≤ finrank ℂ E) (g : deck p) :
    ∃ A : E ≃ₜ E, Differentiable ℂ A ∧ Differentiable ℂ A.symm ∧ A 0 = 0 ∧
      ∀ x : {x : E // x ≠ 0}, A x.val = (g • x).val :=
  exists_extension_punctured_automorphism hE g.val
    (isLocalDiffeomorph_deck hp g) (isLocalDiffeomorph_deck hp g⁻¹)

end ComplexGeometry
