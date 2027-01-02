module

import ComplexGeometry.Surface.Classification.Table.ModelColumns
import ComplexGeometry.Surface.Classification.Table.OrderColumn
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Table.Columns
public import ComplexGeometry.Surface.Classification.Table.Membership
import ComplexGeometry.Surface.MinimalModel.CanonicalOrder

/-!
# Three columns of Table 10 and the period of the plurigenera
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

theorem table_columns_of_cases (h : M.HasClass c)
    (h₀ : algebraicDimension E M.Space = 0 →
      IsClassVII E M.Space ∨ IsK3Surface E M.Space ∨ IsComplexTorus E M.Space)
    (hb : algebraicDimension E M.Space = 2 →
      firstBettiNumber M.Space = ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) :
    c.PermitsAlgebraicDimension (algebraicDimension E X) ∧
      c.PermitsFirstBettiNumber (firstBettiNumber X) ∧
      c.PermitsCanonicalOrder (firstBettiNumber X) (canonicalOrder E M.Space) :=
  ⟨M.permitsAlgebraicDimension_of_cases h h₀ hb,
    M.permitsFirstBettiNumber_of_periods h hb,M.permitsCanonicalOrder h⟩

/-- For a surface in any row of Kodaira dimension zero, the least
positive nonempty degree divides twelve and is the period of the full
sequence of plurigenera. -/
theorem plurigenera_of_hasClass (h : M.HasClass c) (hk : kodairaDimension E X = 0) :
    canonicalOrder E M.Space ∣ 12 ∧
      firstPluricanonicalDegree E X = canonicalOrder E M.Space ∧
      ∀ m, plurigenus E X m = if canonicalOrder E M.Space ∣ m then 1 else 0 := by
  have hp := M.canonicalOrder_pos_of_hasClass h hk
  have he := M.firstPluricanonicalDegree_eq_order hp
  refine ⟨?_,he,fun m ↦ ?_⟩
  · have hn := M.permitsCanonicalOrder h
    have : canonicalOrder E M.Space = 1 ∨ canonicalOrder E M.Space = 2 ∨
        canonicalOrder E M.Space = 3 ∨ canonicalOrder E M.Space = 4 ∨
        canonicalOrder E M.Space = 6 := by
      cases c <;> simp only [SurfaceClass.PermitsCanonicalOrder] at hn <;> omega
    rcases this with h₁ | h₂ | h₃ | h₄ | h₆ <;> simp_all only <;> decide
  · rw [plurigenus_of_kodairaDimension_le_zero E X hk.le m,he]

/-- On the source of a nonempty contraction sequence the canonical
bundle has infinite order, even in Kodaira dimension zero. -/
theorem canonicalOrder_source_of_hasClass (h : M.HasClass c) :
    canonicalOrder E X =
      if M.steps = 0 ∧ kodairaDimension E X = 0 then firstPluricanonicalDegree E X else 0 := by
  rw [M.canonicalOrder_eq_ite_steps,M.canonicalOrder_eq_of_hasClass h]
  by_cases h0 : M.steps = 0 <;> simp [h0]

end ComplexGeometry.MinimalModel
