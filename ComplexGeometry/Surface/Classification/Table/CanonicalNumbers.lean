module

import ComplexGeometry.Surface.MinimalModel.GeneralType
import ComplexGeometry.Surface.MinimalModel.Square
public import ComplexGeometry.Surface.MinimalModel.Invariants
public import ComplexGeometry.Surface.Classification.Table.Membership
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.MinimalModel.CanonicalDegrees

/-!
# Canonical square before and after contraction
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

open Module

open scoped ENat

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) {c : SurfaceClass}

theorem canonicalSquare_eq_neg_steps_of_lt_two (hn : kodairaDimension E X ≠ ⊥)
    (hl : kodairaDimension E X < 2) :
    canonicalSquare X M.finrank = -(M.steps : ℤ) := by
  rw [M.kodairaDimension_eq] at hn hl
  have he := M.canonicalSquare_eq M.finrank
  rw [M.minimal.canonicalSquare_eq_zero_of_kodairaDimension_lt_two hn hl] at he
  omega

/-- With nonnegative Kodaira dimension, the sign test on the source
must include the number of contractions. -/
theorem kodairaDimension_eq_two_iff_pos_with_steps (hn : kodairaDimension E X ≠ ⊥) :
    kodairaDimension E X = 2 ↔ 0 < canonicalSquare X M.finrank + (M.steps : ℤ) := by
  rw [M.kodairaDimension_eq] at hn ⊢
  rw [M.minimal.kodairaDimension_eq_two_iff hn,M.canonicalSquare_eq]

/-- Rows four through nine have Kodaira dimension zero or one. -/
theorem canonicalSquare_zero_of_middle_class (h : M.HasClass c)
    (hr : c ≠ .rational) (hv : c ≠ .classVII) (hu : c ≠ .ruled) (hg : c ≠ .generalType) :
    canonicalSquare M.Space M.finrank = 0 ∧
      canonicalSquare X M.finrank = -(M.steps : ℤ) := by
  have he := M.matches_of_hasClass h
  have hk : kodairaDimension E X = 0 ∨ kodairaDimension E X = 1 := by
    cases c <;> simp [SurfaceClass.Matches] at he hr hv hu hg <;> tauto
  have hs : canonicalSquare X M.finrank = -(M.steps : ℤ) := by
    rcases hk with hk|hk <;> apply M.canonicalSquare_eq_neg_steps_of_lt_two <;> simp [hk]
  exact ⟨by rw [M.canonicalSquare_eq,hs,neg_add_cancel],hs⟩

theorem canonicalSquare_pos_of_generalType (h : M.HasClass .generalType) :
    0 < canonicalSquare M.Space M.finrank ∧
      -(M.steps : ℤ) < canonicalSquare X M.finrank := by
  have hg : IsSurfaceOfGeneralType E M.Space := h
  have hp := M.minimal.canonicalSquare_pos_of_kodairaDimension_two hg.2
  exact ⟨hp,by rw [M.canonicalSquare_eq] at hp; omega⟩

end ComplexGeometry.MinimalModel
