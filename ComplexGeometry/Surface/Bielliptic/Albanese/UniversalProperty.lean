module

import ComplexGeometry.Surface.Bielliptic.Albanese.MapLift
public import ComplexGeometry.Torus.Albanese.Basic
import ComplexGeometry.Torus.Affine
import ComplexGeometry.Algebra.Affine.UniqueAffine
public import ComplexGeometry.Surface.Bielliptic.Presentation.Quotient
public import ComplexGeometry.Surface.EllipticBundle.Period.BundlePeriods
import ComplexGeometry.Surface.Bielliptic.Group.Deck

/-!
# The horizontal projection is an Albanese map
-/

public section

open Function Set Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

universe v

namespace BiellipticData.IsPresentation

variable {n m : ℕ} {d : BiellipticData n m} {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  {π : d.Product → Y} (h : d.IsPresentation E π)

include h

theorem isAlbaneseMap_horizontal [DiscreteTopology (horizontalPeriods (π ∘ d.project))]
    {p : Y → EllipticQuotient (horizontalPeriods (π ∘ d.project))}
    (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
    (he : ∀ x, p (π (d.project x)) =
      translationProjection (horizontalPeriods (π ∘ d.project)) x.1) :
    IsAlbaneseMap.{v} E p := by
  obtain ⟨_, hlat⟩ := h.horizontal_lattice
  refine ⟨hlat, hp, ?_⟩
  intro F _ _ _ K _ _ f hf
  obtain ⟨A, b, hA, hfb⟩ := h.exists_horizontal_lift K hf
  obtain ⟨q, hq, _, _, hqa⟩ := exists_torus_affine (horizontalPeriods (π ∘ d.project)) K A hA b
  refine ⟨⟨q, translationProjection K b⟩, ⟨hq, ?_⟩, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := (h.surjective.comp (show Surjective d.project from Quotient.mk_surjective)) y
    rw [← hx]
    change f (π (d.project x)) = q (p (π (d.project x))) + translationProjection K b
    rw [he x, hqa]
    exact hfb x
  · intro a ha
    apply eq_affine_of_surjective hs
    intro y
    exact (ha.2 y).symm.trans (by
      obtain ⟨x, hx⟩ := (h.surjective.comp (show Surjective d.project from Quotient.mk_surjective)) y
      rw [← hx]
      change f (π (d.project x)) = q (p (π (d.project x))) + translationProjection K b
      rw [he x, hqa]
      exact hfb x)

end BiellipticData.IsPresentation

end ComplexGeometry
