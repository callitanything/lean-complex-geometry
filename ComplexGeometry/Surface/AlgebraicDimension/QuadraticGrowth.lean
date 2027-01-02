module

import ComplexGeometry.Manifold.Canonical.Growth.TaylorBound
import ComplexGeometry.Algebra.Polynomial.QuadraticLower
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod

/-!
# From a quadratic lower estimate to Kodaira dimension two
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped ENat

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

private theorem two_le_of_one_lt {x : WithBot ℕ∞} (h : 1 < x) : 2 ≤ x := by
  cases x with
  | bot => simp at h
  | coe n =>
    change (↑(2 : ℕ∞) : WithBot ℕ∞) ≤ ↑n
    apply WithBot.coe_le_coe.mpr
    have hn : (1 : ℕ∞) < n := WithBot.coe_lt_coe.mp h
    cases n using ENat.recTopCoe with
    | top => exact le_top
    | coe n =>
      have : 1 < n := by exact_mod_cast hn
      exact_mod_cast (show 2 ≤ n from this)

/-- The lower bound can be restricted to an unbounded subsequence in one
arithmetic progression of degrees. -/
theorem IsCompactComplexSurface.kodairaDimension_eq_two_of_quadratic
    (S : IsCompactComplexSurface E M) {a b : ℤ} {c d : ℕ} (ha : 0 < a)
    (h : ∃ᶠ m : ℕ in atTop, a * (m : ℤ) * (m - 1) + b ≤
      (c : ℤ) * plurigenus E M (d * m)) :
    kodairaDimension E M = 2 := by
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [S.dimension]; decide)
  have := S.hausdorff
  have := S.compact
  refine le_antisymm (by simpa [S.dimension] using kodairaDimension_le_finrank E M)
    (two_le_of_one_lt (lt_of_not_ge fun hk ↦ ?_))
  obtain ⟨C, _, hC⟩ := plurigenus_bound_of_kodairaDimension_le E M (k := 1) (by simpa using hk)
  exact not_linear_bound_of_quadratic ha h C (by simpa using hC)

/-- The numerical implication in BHPV VI.2.2. The inequality is written
after clearing its denominator and keeps the Euler characteristic signed. -/
theorem IsCompactComplexSurface.kodairaDimension_eq_two_of_plurigenus_estimate
    (S : IsCompactComplexSurface E M) {a χ : ℤ} (ha : 0 < a)
    (h : ∀ m : ℕ, 2 ≤ m → (m : ℤ) * (m - 1) * a + 2 * χ ≤
      2 * (plurigenus E M m : ℤ)) :
    kodairaDimension E M = 2 := by
  apply S.kodairaDimension_eq_two_of_quadratic (b := 2 * χ) (c := 2) (d := 1) ha
  apply Filter.Eventually.frequently
  filter_upwards [eventually_ge_atTop 2] with m hm
  rw [one_mul, Nat.cast_ofNat, mul_assoc a, mul_comm a]
  exact h m hm

end ComplexGeometry
