module

import ComplexGeometry.Manifold.Canonical.Growth.Comparison
import ComplexGeometry.LineBundle.Growth.Characterization
public import ComplexGeometry.LineBundle.Section.Operations
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Algebra.Polynomial.QuadraticLower
import ComplexGeometry.LineBundle.Growth.AlgebraicBound
import ComplexGeometry.LineBundle.Growth.MeromorphicBound
import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod

/-!
# Algebraic dimension and quadratic growth on compact complex surfaces
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M]
variable [ConnectedSpace M] (S : IsCompactComplexSurface E M)

include S

omit [ConnectedSpace M] in
theorem IsCompactComplexSurface.algebraicDimension_le_two :
    algebraicDimension E M ≤ 2 := by
  have := S.compact
  have := S.hausdorff
  simpa [S.dimension] using algebraicDimension_le_finrank E M

omit [ConnectedSpace M] in
/-- The three values in the case distinction by algebraic dimension. -/
theorem IsCompactComplexSurface.algebraicDimension_cases :
    algebraicDimension E M = 0 ∨ algebraicDimension E M = 1 ∨ algebraicDimension E M = 2 := by
  rcases S.algebraicDimension_le_two.eq_or_lt with h | h
  · exact Or.inr (.inr h)
  have h1 : algebraicDimension E M ≤ 1 := by
    simpa using (Cardinal.lt_natCast_add_one_iff (n := 1)).mp (by simpa only [Nat.cast_one, one_add_one_eq_two] using h)
  rcases h1.eq_or_lt with he | he
  · exact Or.inr (.inl he)
  exact Or.inl (Cardinal.lt_one_iff.mp he)

theorem IsCompactComplexSurface.algebraicDimension_eq_two_of_kodairaDimension
    (h : kodairaDimension E M = 2) : algebraicDimension E M = 2 := by
  have := S.compact
  have := S.hausdorff
  refine le_antisymm S.algebraicDimension_le_two ?_
  simpa using nat_le_algebraicDimension_of_le_kodairaDimension E M (k := 2) (by simp [h])

/-- Positive quadratic growth along any unbounded subsequence of multiples suffices. -/
theorem IsCompactComplexSurface.algebraicDimension_eq_two_of_quadratic
    {ι : Type*} (L : LineCocycle E M ι) {a b : ℤ} {c d : ℕ} (ha : 0 < a)
    (h : ∃ᶠ m : ℕ in atTop, a * (m : ℤ) * (m - 1) + b ≤
      (c : ℤ) * finrank ℂ (L.power (d * m : ℕ)).sections) :
    algebraicDimension E M = 2 := by
  have := S.compact
  have := S.hausdorff
  rcases S.algebraicDimension_le_two.eq_or_lt with he | he
  · exact he
  have h1 := (Cardinal.lt_natCast_add_one_iff (n := 1) (c := algebraicDimension E M)).mp
    (by simpa only [Nat.cast_one, one_add_one_eq_two] using he)
  obtain ⟨C, _, hC⟩ := L.exists_power_bound_of_algebraicDimension_le h1
  exact (not_linear_bound_of_quadratic (P := fun j ↦ finrank ℂ (L.power (j : ℕ)).sections)
    ha h C (by simpa using hC)).elim

theorem IsCompactComplexSurface.algebraicDimension_eq_two_iff_power_lower :
    algebraicDimension E M = 2 ↔ ∃ L : LineCocycle E M (Fin 2 → M), ∀ m : ℕ,
      (m + 1) ^ 2 ≤ 9 * finrank ℂ (L.power m).sections := by
  have := S.compact
  have := S.hausdorff
  rw [le_antisymm_iff, and_iff_right S.algebraicDimension_le_two]
  simpa using (nat_le_algebraicDimension_iff_power_lower (E := E) (M := M) 2)

end ComplexGeometry
