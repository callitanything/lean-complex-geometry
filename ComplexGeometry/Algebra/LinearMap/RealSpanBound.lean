module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Counting vectors independent over the reals in a complex span
-/

public section

open Module

namespace ComplexGeometry

variable {I J V : Type} [Fintype I] [Fintype J] [AddCommGroup V] [Module ℂ V]
  (x : I → V) (s : J → V)
  (hx : ∀ a : I → ℝ, (∑ i, (a i : ℂ) • x i) = 0 → ∀ i, a i = 0)
  (h : ∀ i, x i ∈ Submodule.span ℂ (Set.range s))

include h hx

theorem card_le_twice_card_of_realIndependent :
    Fintype.card I ≤ 2 * Fintype.card J := by
  classical
  choose f hf using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h i)
  have hlin : LinearIndependent ℝ f := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    apply hx a ?_ i
    calc
      (∑ k, (a k : ℂ) • x k) =
          ∑ k, ∑ j, ((a k : ℂ) * f k j) • s j := by
            apply Finset.sum_congr rfl
            intro k _
            rw [← hf k, Finset.smul_sum]
            simp only [smul_smul]
      _ = ∑ j, (∑ k, (a k : ℂ) * f k j) • s j := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul]
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hj := congrFun ha j
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Complex.real_smul] at hj
        rw [hj, zero_smul]
  have hh := hlin.fintype_card_le_finrank
  simpa [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm] using hh

end ComplexGeometry
