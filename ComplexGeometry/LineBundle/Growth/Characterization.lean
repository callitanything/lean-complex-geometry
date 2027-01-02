module

import ComplexGeometry.LineBundle.Growth.AlgebraicBound
import ComplexGeometry.Algebra.Polynomial.IndependentGenerators
public import ComplexGeometry.LineBundle.Section.Operations
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
import ComplexGeometry.Algebra.Polynomial.GrowthOnSupport
import ComplexGeometry.LineBundle.Growth.MeromorphicBound
import ComplexGeometry.Manifold.Meromorphic.Field

/-!
# Algebraic dimension as the largest growth exponent of powers of a line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M]
variable [CompactSpace M] [T2Space M] [ConnectedSpace M] {k : ℕ}

theorem nat_le_algebraicDimension_of_power_lower {ι : Type*} (L : LineCocycle E M ι)
    {B : ℕ} (h : ∀ m : ℕ, (m + 1) ^ k ≤ B * finrank ℂ (L.power m).sections) :
    (k : Cardinal) ≤ algebraicDimension E M := by
  cases k with
  | zero => simp
  | succ k =>
    by_contra! hn
    rw [Nat.cast_succ, Cardinal.lt_natCast_add_one_iff] at hn
    obtain ⟨C, _, hC⟩ := L.exists_power_bound_of_algebraicDimension_le hn
    apply Nat.not_succ_le_self k
    apply exponent_le_of_growth (C := B * C) (d := 1)
    intro m
    rw [one_mul, mul_assoc]
    exact (h m).trans (Nat.mul_le_mul_left _ (hC _))

/-- The line can be chosen with a nonzero section, so the estimate holds
in every degree. The constant depends only on the requested exponent. -/
theorem nat_le_algebraicDimension_iff_power_lower (k : ℕ) :
    (k : Cardinal) ≤ algebraicDimension E M ↔
      ∃ L : LineCocycle E M (Fin k → M), ∀ m : ℕ,
        (m + 1) ^ k ≤ (k + 1) ^ k * finrank ℂ (L.power m).sections := by
  refine ⟨fun hk ↦ ?_, fun ⟨L, h⟩ ↦ nat_le_algebraicDimension_of_power_lower L h⟩
  obtain ⟨_, _, hf⟩ := exists_algebraicIndependent_in_generators
    (Algebra.adjoin_univ ℂ (meromorphicFunctions E M)) hk
  obtain ⟨L, hL⟩ := exists_power_lower_of_independent_functions hf
  refine ⟨L, fun m ↦ ?_⟩
  let n := m / (k + 1)
  have hn : k * n ≤ m :=
    (Nat.mul_le_mul_right n (Nat.le_succ k)).trans (Nat.mul_div_le m (k + 1))
  have hm : m + 1 ≤ (k + 1) * (n + 1) := Nat.lt_mul_div_succ m (Nat.succ_pos k)
  refine (Nat.pow_le_pow_left hm k).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (hL n m hn)

end ComplexGeometry
