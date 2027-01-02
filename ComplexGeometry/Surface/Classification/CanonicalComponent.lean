module

import ComplexGeometry.Manifold.Canonical.Cover.ComponentVolume
import ComplexGeometry.Surface.Kodaira.Ascent
import ComplexGeometry.Surface.Bielliptic.Presentation.Cover
public import ComplexGeometry.Manifold.Canonical.Cover.RootComponent
public import ComplexGeometry.Surface.Kodaira.Group.Fundamental
public import ComplexGeometry.Surface.Kodaira.Tower
import ComplexGeometry.Surface.EllipticBundle.Order
import ComplexGeometry.Surface.Kodaira.SecondaryKodaira

/-!
# Surface types of canonical root components

The exponent defining the full root space may be any positive multiple
of the canonical order realized by a frame.
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry.CanonicalRoot

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {n : ℕ} {s : canonicalPower E M n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

theorem canonicalOrder_component : canonicalOrder E (component a) = 1 := by
  apply (canonicalOrder_eq_one_iff E (component a)).mpr
  exact mem_trivialDegrees_iff.mpr ⟨(componentVolume a).val,
    (componentVolume a).property, componentVolume_ne_zero a⟩

theorem primary_component
    (h : IsPrimaryKodairaSurface E M ∨ IsSecondaryKodairaSurface E M) :
    IsPrimaryKodairaSurface E (component a) := by
  have hM := h.elim (fun h ↦ h.1) (fun h ↦ h.1)
  let := hM.hausdorff
  let := hM.connected
  let := hM.compact
  rcases h with hp | hs
  · exact hp.of_compact_localDiffeomorph (isLocalDiffeomorph_componentBase a)
  · rcases hs.of_compact_localDiffeomorph (isLocalDiffeomorph_componentBase a) with hp | hs
    · exact hp
    · have ho := hs.canonicalOrder_cases
      rw [canonicalOrder_component a] at ho
      omega

theorem primaryCover_componentBase
    (h : IsPrimaryKodairaSurface E M ∨ IsSecondaryKodairaSurface E M) :
    IsPrimaryKodairaCover E (componentBase a) := by
  have hM := h.elim (fun h ↦ h.1) (fun h ↦ h.1)
  let := hM.hausdorff
  let := hM.connected
  exact ⟨primary_component a h, isLocalDiffeomorph_componentBase a, surjective_componentBase a⟩

theorem ellipticBundle_component (h : IsBiellipticSurface E M) :
    HasEllipticBundle E (component a) ∧ firstBettiNumber (component a) = 4 := by
  let := h.1.hausdorff
  let := h.1.connected
  let := h.1.compact
  rcases h.of_compact_localDiffeomorph (isLocalDiffeomorph_componentBase a) with hb | ⟨he, hb, _⟩
  · have ho := hb.canonicalOrder_cases
    rw [canonicalOrder_component a] at ho
    omega
  · exact ⟨he, hb⟩

end ComplexGeometry.CanonicalRoot
