module

import ComplexGeometry.LineBundle.Cohomology.SerreDuality
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import Mathlib.Algebra.BigOperators.Intervals
import ComplexGeometry.Sheaf.Duality.Dimensions

/-!
# Euler characteristics and Serre duality

The alternating sums of complementary cohomology dimensions differ by the
parity of the complex dimension. No connectedness assumption is needed.
-/

@[expose] public noncomputable section

open Module IsManifold CategoryTheory
open scoped ContDiff Manifold

namespace ComplexGeometry

private theorem alternating_complement (n : ℕ) (a b : ℕ → ℕ)
    (h : ∀ q l, q + l = n → a q = b l) :
    (∑ q ∈ Finset.range (n + 1), (-1 : ℤ) ^ q * (b q : ℤ)) =
      (-1 : ℤ) ^ n * ∑ q ∈ Finset.range (n + 1), (-1 : ℤ) ^ q * (a q : ℤ) := by
  rw [← Finset.sum_range_reflect (fun q ↦ (-1 : ℤ) ^ q * (b q : ℤ)) (n + 1)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hqn : q ≤ n := by have := Finset.mem_range.mp hq; omega
  have hadd : q + (n - q) = n := Nat.add_sub_of_le hqn
  have hs : (-1 : ℤ) ^ n * (-1 : ℤ) ^ q = (-1 : ℤ) ^ (n - q) := by
    calc
      (-1 : ℤ) ^ n * (-1 : ℤ) ^ q =
          ((-1 : ℤ) ^ q * (-1 : ℤ) ^ (n - q)) * (-1 : ℤ) ^ q := by rw [← pow_add (-1 : ℤ) q (n - q), hadd]
      _ =
          ((-1 : ℤ) ^ q * (-1 : ℤ) ^ q) * (-1 : ℤ) ^ (n - q) := by ring
      _ = (-1 : ℤ) ^ (n - q) := by
        rw [← pow_add, ← two_mul, pow_mul]
        simp
  simp only [Nat.add_sub_cancel, h q (n - q) hadd]
  rw [← hs]
  ring

namespace LineCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X]
variable {ι : Type*} (L : LineCocycle E X ι)

/-- Serre symmetry for the Euler characteristic of a holomorphic line. -/
theorem holomorphicEulerChar_homLine_canonical :
    (L.homLine (canonicalLine E X)).holomorphicEulerChar =
      (-1 : ℤ) ^ finrank ℂ E * L.holomorphicEulerChar := by
  rw [holomorphicEulerChar, holomorphicEulerChar,
    moduleEulerChar_eq_sum (n := finrank ℂ E + 1)
      (fun q hq ↦ (L.homLine (canonicalLine E X)).subsingleton_cohomology_of_finrank_lt (by omega)),
    moduleEulerChar_eq_sum (n := finrank ℂ E + 1)
      (fun q hq ↦ L.subsingleton_cohomology_of_finrank_lt (by omega))]
  exact alternating_complement _ _ _ (fun q l h ↦ L.finrank_serre h)

end LineCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X]

/-- Serre symmetry for the canonical line and the structure sheaf. -/
theorem canonical_holomorphicEulerChar :
    (canonicalLine E X).holomorphicEulerChar =
      (-1 : ℤ) ^ finrank ℂ E * structureEulerChar E X := by
  let e : E ≃L[ℂ] (Fin (finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℂ).symm
  have h (q l : ℕ) (hql : q + l = finrank ℂ E) :
      finrank ℂ ((LineCocycle.trivial E X).cohomology q) =
        finrank ℂ ((canonicalLine E X).cohomology l) := by
    exact (moduleCohomologyEquiv q (LineCocycle.trivialModuleIso E X)).finrank_eq.trans
      (SerreDuality.dual_canonical E X e (q := l) (l := q) (by omega)).symm
  change (canonicalLine E X).holomorphicEulerChar =
    (-1 : ℤ) ^ finrank ℂ E * (LineCocycle.trivial E X).holomorphicEulerChar
  rw [LineCocycle.holomorphicEulerChar, LineCocycle.holomorphicEulerChar,
    moduleEulerChar_eq_sum (n := finrank ℂ E + 1)
      (fun q hq ↦ (canonicalLine E X).subsingleton_cohomology_of_finrank_lt (by omega)),
    moduleEulerChar_eq_sum (n := finrank ℂ E + 1)
      (fun q hq ↦ (LineCocycle.trivial E X).subsingleton_cohomology_of_finrank_lt (by omega))]
  exact alternating_complement _ _ _ h

end ComplexGeometry
