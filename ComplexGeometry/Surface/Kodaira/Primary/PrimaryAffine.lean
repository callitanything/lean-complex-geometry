module

import ComplexGeometry.Surface.Kodaira.Primary.PrimaryCoordinates
public import ComplexGeometry.Surface.Kodaira.Group.PlaneQuotient
import ComplexGeometry.Surface.EllipticBundle.Betti

/-!
# Primary Kodaira surfaces as compact affine quotients
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

theorem IsPrimaryKodairaSurface.exists_affine_presentation
    (h : IsPrimaryKodairaSurface E Y) :
    ∃ (d : KodairaData) (p : ℂ × ℂ → Y), d.c ≠ 0 ∧ d.IsPresentation E p := by
  have := h.1.hausdorff
  have := h.1.manifold
  obtain ⟨B, F, _, _, _, _, f, hf⟩ := h.2.2
  obtain ⟨t⟩ := hf.nonempty_ellipticCoordinates
  obtain ⟨b, c, q, ha, _, hp⟩ :=
    t.exists_affine_presentation h.1.dimension (t.firstBettiNumber_eq_three_iff.mp h.2.1).1
  exact ⟨ha.data, t.shifted b, (hp.primary_iff h.1.dimension).mp h, hp⟩

theorem IsPrimaryKodairaSurface.exists_affine_quotient
    (h : IsPrimaryKodairaSurface E Y) :
    ∃ d : KodairaData, d.c ≠ 0 ∧ Nonempty (d.Surface ≃ₘ⟮𝓘(ℂ, ℂ × ℂ), 𝓘(ℂ, E)⟯ Y) := by
  obtain ⟨d, p, hc, hp⟩ := h.exists_affine_presentation
  obtain ⟨e, _⟩ := hp.exists_diffeomorph
  exact ⟨d, hc, ⟨e⟩⟩

theorem isPrimaryKodairaSurface_iff_affine [T2Space Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
    (hE : finrank ℂ E = 2) :
    IsPrimaryKodairaSurface E Y ↔
      ∃ d : KodairaData, d.c ≠ 0 ∧ Nonempty (d.Surface ≃ₘ⟮𝓘(ℂ, ℂ × ℂ), 𝓘(ℂ, E)⟯ Y) := by
  refine ⟨IsPrimaryKodairaSurface.exists_affine_quotient, ?_⟩
  rintro ⟨d, hc, ⟨e⟩⟩
  exact ((KodairaData.presentation_of_diffeomorph e).primary_iff hE).mpr hc

end ComplexGeometry
