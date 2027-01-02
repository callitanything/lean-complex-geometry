module

import ComplexGeometry.Surface.EllipticBundle.Order
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Surface.EllipticBundle.Betti

/-!
# Recognizing a primary Kodaira surface from an elliptic bundle
-/

public section

open Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]

theorem HasEllipticBundle.isPrimaryKodairaSurface_iff (h : HasEllipticBundle E Y)
    (hY : IsCompactComplexSurface E Y) (y : Y) :
    IsPrimaryKodairaSurface E Y ↔
      canonicalOrder E Y = 1 ∧ ¬IsMulCommutative (FundamentalGroup Y y) := by
  have := hY.hausdorff
  have := hY.connected
  have := hY.compact
  constructor
  · intro hp
    exact ⟨hp.canonicalOrder_eq_one, (hp.nilpotent_noncommutative y).2⟩
  · rintro ⟨ho, hn⟩
    refine ⟨hY, ?_, h⟩
    obtain ⟨B, F, _, _, _, _, f, hf⟩ := h
    obtain ⟨t⟩ := hf.nonempty_ellipticCoordinates
    apply t.firstBettiNumber_eq_three_iff.mpr
    constructor
    · have he : orderOf t.linearCharacter = 1 := by
        rw [← t.canonicalOrder_eq hY.dimension]
        exact ho
      exact orderOf_eq_one_iff.mp he
    · intro hd
      have hc := (commutator_eq_bot_iff (deck t.proj)).mp hd
      obtain ⟨e⟩ := t.fundamentalGroup y
      apply hn
      let _ := hc
      exact ⟨⟨fun a b => e.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩

end ComplexGeometry
