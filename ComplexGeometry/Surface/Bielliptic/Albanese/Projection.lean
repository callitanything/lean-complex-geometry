module

import ComplexGeometry.Surface.Bielliptic.Group.Deck
import ComplexGeometry.Manifold.Quotient.QuotientModels
public import ComplexGeometry.Surface.Bielliptic.Presentation.Quotient
public import ComplexGeometry.Surface.EllipticBundle.Period.BundlePeriods
import ComplexGeometry.Topology.Covering.Deck.LiftedDeck
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Projection of a bi-elliptic product quotient to its horizontal elliptic curve
-/

public section

open Function Set Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

namespace BiellipticData.IsPresentation

variable {n m : ℕ} {d : BiellipticData n m} {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  {π : d.Product → Y} (h : d.IsPresentation E π)

include h

theorem sub_mem_horizontal {x y : ℂ × ℂ} (he : π (d.project x) = π (d.project y)) :
    x.1 - y.1 ∈ horizontalPeriods (π ∘ d.project) := by
  obtain ⟨g, hg, _⟩ := existsUnique_smul_of_quotient h.universal y x he.symm
  have hm := horizontalPeriods_of_deck_shift (h.fst_smul g)
  have heq : x.1 - y.1 = (g • (0 : ℂ × ℂ)).1 := by
    rw [← hg, h.fst_smul, add_sub_cancel_left]
  rw [heq]
  exact hm

theorem existsUnique_horizontal [DiscreteTopology (horizontalPeriods (π ∘ d.project))] :
    ∃! p : Y → EllipticQuotient (horizontalPeriods (π ∘ d.project)),
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p ∧ Surjective p ∧
      ∀ x, p (π (d.project x)) = translationProjection (horizontalPeriods (π ∘ d.project)) x.1 := by
  classical
  let P : ℂ × ℂ → Y := π ∘ d.project
  have hs : Surjective P := h.surjective.comp Quotient.mk_surjective
  obtain ⟨s, hs'⟩ := hs.hasRightInverse
  let p : Y → EllipticQuotient (horizontalPeriods P) :=
    fun y ↦ translationProjection (horizontalPeriods P) (s y).1
  have hp (x : ℂ × ℂ) : p (P x) = translationProjection (horizontalPeriods P) x.1 := by
    apply (translationProjection_eq_iff (horizontalPeriods P)).mpr
    exact h.sub_mem_horizontal (hs' (P x))
  have hl : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ P :=
    fun x ↦ (isLocalDiffeomorph_translationProjection d.lattice x).comp _ _
      (h.localDiffeomorph (d.project x))
  refine ⟨p, ⟨?_, ?_, hp⟩, ?_⟩
  · apply contMDiff_of_surjective_chart hl hs
    have he : p ∘ P = translationProjection (horizontalPeriods P) ∘ Prod.fst := funext hp
    rw [he]
    exact (isLocalDiffeomorph_translationProjection (horizontalPeriods P)).contMDiff.comp
      contDiff_fst.contMDiff
  · intro y
    obtain ⟨z, rfl⟩ := (show Surjective (translationProjection (horizontalPeriods P)) from
      Quotient.mk_surjective) y
    exact ⟨P (z, 0), hp (z, 0)⟩
  · intro q hq
    funext y
    obtain ⟨x, rfl⟩ := hs y
    exact (hq.2.2 x).trans (hp x).symm

end BiellipticData.IsPresentation

end ComplexGeometry
