module

import ComplexGeometry.Surface.Kodaira.Map.Image
public import ComplexGeometry.Algebra.Affine.FiberMap
public import ComplexGeometry.Surface.Intersection.Curve.EmbeddedElliptic
public import ComplexGeometry.Surface.Kodaira.Group.Fundamental
public import ComplexGeometry.Surface.Kodaira.Tower
import ComplexGeometry.Surface.Kodaira.Group.PlaneDeck
import ComplexGeometry.Surface.Kodaira.Map.MapTower
import ComplexGeometry.Surface.Kodaira.Primary.PrimaryAffine

/-!
# Holomorphic maps of primary and secondary Kodaira surfaces
-/

@[expose] public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry

universe u v

variable {E F : Type*} {X : Type u} {Y : Type v}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace Y] [ChartedSpace F Y]

/-- Both classes of Kodaira surfaces, as defined by a bundle or a finite cover. -/
def IsKodairaSurface (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] : Prop :=
  IsPrimaryKodairaSurface E X ∨ IsSecondaryKodairaSurface E X

theorem IsPrimaryKodairaSurface.idCover (h : IsPrimaryKodairaSurface E X) :
    IsPrimaryKodairaCover E (id : X → X) :=
  ⟨h, (Diffeomorph.refl _ _ _).isLocalDiffeomorph, surjective_id⟩

namespace IsKodairaSurface

theorem surface (h : IsKodairaSurface E X) : IsCompactComplexSurface E X :=
  h.elim And.left And.left

theorem exists_primaryCover (h : IsKodairaSurface E X) :
    ∃ (U : Type u) (_ : TopologicalSpace U) (_ : ChartedSpace E U) (σ : U → X),
      IsPrimaryKodairaCover E σ := by
  rcases h with h | ⟨_, _, U, _, _, hu, σ, hd, hs⟩
  · exact ⟨X, _, _, id, h.idCover⟩
  exact ⟨U, _, _, σ, hu, hd, hs⟩

theorem exists_affine_cover (h : IsKodairaSurface E X) :
    ∃ p : ℂ × ℂ → X, IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ p ∧
      IsQuotientCoveringMap p (deck p) ∧ ∀ g : deck p,
        ∃ A : AffineFiberMap, (∀ z : ℂ × ℂ, g • z = A.apply z) ∧
          IsOfFinOrder A.a ∧ A.r = 1 := by
  have := h.surface.hausdorff
  obtain ⟨U, _, _, σ, hs⟩ := h.exists_primaryCover
  obtain ⟨d, p, _, hp⟩ := hs.primary.exists_affine_presentation
  exact ⟨σ ∘ p, fun z ↦ (hp.localDiffeomorph z).comp _ _ (hs.localDiffeomorph _),
    hs.plane_quotient hp, hs.plane_deck hp⟩

theorem image_cases (hx : IsKodairaSurface E X) (hy : IsKodairaSurface F Y)
    {f : X → Y} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) :
    (Surjective f ∧ IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) ∨
    (¬Surjective f ∧ ((∃ y : Y, ∀ x, f x = y) ∨ IsEmbeddedEllipticCurve F (range f))) := by
  have := hy.surface.hausdorff
  obtain ⟨U, _, _, σ, hs⟩ := hx.exists_primaryCover
  obtain ⟨V, _, _, π, ht⟩ := hy.exists_primaryCover
  exact hs.image_cases ht hf

theorem finiteCovering_of_surjective (hx : IsKodairaSurface E X) (hy : IsKodairaSurface F Y)
    {f : X → Y} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) (hs : Surjective f) :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f ∧ IsCoveringMap f ∧
      ∀ y, Finite {x // f x = y} := by
  have := hx.surface.compact
  have := hx.surface.hausdorff
  have := hy.surface.hausdorff
  have hd := ((hx.image_cases hy hf).resolve_right fun h ↦ h.1 hs).2
  have hc := isLocalHomeomorph_iff_isCoveringMap.mp hd.isLocalHomeomorph
  refine ⟨hd, hc, fun y ↦ ?_⟩
  have hk : IsCompact (f ⁻¹' {y}) := (isClosed_singleton.preimage hf.continuous).isCompact
  exact (hk.finite ⟨(hc y).1⟩).to_subtype

theorem isEmbeddedEllipticCurve_of_not_surjective
    (hx : IsKodairaSurface E X) (hy : IsKodairaSurface F Y) {f : X → Y}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) (hs : ¬Surjective f)
    {x z : X} (hne : f x ≠ f z) : IsEmbeddedEllipticCurve F (range f) := by
  apply ((hx.image_cases hy hf).resolve_left fun h ↦ hs h.1).2.resolve_left
  rintro ⟨y, hy⟩
  exact hne ((hy x).trans (hy z).symm)

end IsKodairaSurface

end ComplexGeometry
