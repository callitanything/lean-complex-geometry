module

import ComplexGeometry.Surface.EllipticBundle.Order
import ComplexGeometry.Surface.Classification.CoverClasses
import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
public import ComplexGeometry.Surface.Kodaira.Group.Fundamental

/-!
# Pluricanonical systems of bi-elliptic and Kodaira surfaces
-/

public section

open Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]

theorem IsPrimaryKodairaSurface.kodairaDimension_eq_zero (h : IsPrimaryKodairaSurface E Y) :
    kodairaDimension E Y = 0 := by
  have := h.1.hausdorff
  have := h.1.compact
  have := h.1.connected
  exact h.2.2.kodairaDimension_eq_zero h.1.dimension

theorem IsPrimaryKodairaSurface.finrank_canonicalPower (h : IsPrimaryKodairaSurface E Y)
    (m : ℤ) : finrank ℂ (canonicalPower E Y m) = 1 := by
  have := h.1.hausdorff
  have := h.1.compact
  have := h.1.connected
  simp [h.2.2.finrank_canonicalPower h.1.dimension, h.canonicalOrder_eq_one]

theorem IsBiellipticSurface.kodairaDimension_eq_zero (h : IsBiellipticSurface E Y) :
    kodairaDimension E Y = 0 := by
  have := h.1.hausdorff
  have := h.1.compact
  have := h.1.connected
  exact h.2.2.kodairaDimension_eq_zero h.1.dimension

theorem IsBiellipticSurface.finrank_canonicalPower (h : IsBiellipticSurface E Y)
    (m : ℤ) : finrank ℂ (canonicalPower E Y m) =
      if (canonicalOrder E Y : ℤ) ∣ m then 1 else 0 := by
  have := h.1.hausdorff
  have := h.1.compact
  have := h.1.connected
  exact h.2.2.finrank_canonicalPower h.1.dimension m

/-- The precise order list, with existence and without a torus cover hypothesis. -/
theorem exists_bielliptic_of_order_iff (n : ℕ) :
    (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
        (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y),
        IsBiellipticSurface (ℂ × ℂ) Y ∧ canonicalOrder (ℂ × ℂ) Y = n) ↔
      n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  constructor
  · rintro ⟨Y, _, _, _, hb, rfl⟩
    exact hb.canonicalOrder_cases
  · intro hn
    obtain ⟨Y, t, c, m, _, hb, hd⟩ := (exists_bielliptic_of_torus_order_iff n).mpr hn
    exact ⟨Y, t, c, m, hb, hd⟩

namespace IsSecondaryKodairaSurface

theorem canonicalOrder_pos (h : IsSecondaryKodairaSurface E Y) : 0 < canonicalOrder E Y := by
  obtain ⟨hY, _, X, _, _, hX, p, hp, _⟩ := h
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [hY.dimension]; decide)
  have := hY.hausdorff
  have := hY.connected
  have := hX.1.manifold
  have := hX.1.compact
  have := hX.1.hausdorff
  have := hX.1.connected
  apply Nat.pos_of_ne_zero
  rw [ne_eq, ← canonicalOrder_eq_zero_iff_of_compact_localDiffeomorph hp, hX.canonicalOrder_eq_one]
  decide

theorem kodairaDimension_eq_zero (h : IsSecondaryKodairaSurface E Y) :
    kodairaDimension E Y = 0 := by
  have := h.1.hausdorff
  have := h.1.compact
  have := h.1.connected
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [h.1.dimension]; decide)
  exact kodairaDimension_eq_zero_of_torsion E Y h.canonicalOrder_pos
    ((mem_trivialDegrees_iff_order_dvd E Y _).mpr (dvd_refl _))

theorem finrank_canonicalPower (h : IsSecondaryKodairaSurface E Y)
    (m : ℤ) : finrank ℂ (canonicalPower E Y m) =
      if (canonicalOrder E Y : ℤ) ∣ m then 1 else 0 := by
  have := h.1.hausdorff
  have := h.1.compact
  have := h.1.connected
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [h.1.dimension]; decide)
  exact finrank_canonicalPower_of_order E Y h.canonicalOrder_pos m

end IsSecondaryKodairaSurface

end ComplexGeometry
