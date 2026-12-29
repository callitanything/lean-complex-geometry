module

public import ComplexGeometry.Algebra.Polynomial.ExponentBox

/-!
# Distinct sums of affinely independent exponents in fixed total degree
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Radial

variable {ι : Type*} {n : ℕ}

private def castExponent : (ι →₀ ℕ) →+ (ι → ℚ) where
  toFun := exponentVector
  map_zero' := by ext; simp [exponentVector]
  map_add' x y := by ext; simp [exponentVector]

private theorem sum_diff (a : Fin (n + 1) → ι →₀ ℕ) (d : Fin (n + 1) → ℕ) :
    (∑ i : Fin n, (d i.succ : ℚ) •
      (exponentVector (a i.succ) - exponentVector (a 0))) =
    castExponent (∑ i, d i • a i) - (∑ i, d i) • exponentVector (a 0) := by
  change (∑ i : Fin n, (d i.succ : ℚ) •
      (castExponent (a i.succ) - castExponent (a 0))) =
    castExponent (∑ i, d i • a i) - (∑ i, d i) • castExponent (a 0)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [smul_sub, Finset.sum_sub_distrib, map_sum, map_add, map_nsmul,
    Nat.cast_smul_eq_nsmul, add_smul, Finset.sum_smul]
  abel

theorem exponent_sums_injective {a : Fin (n + 1) → ι →₀ ℕ}
    (ha : LinearIndependent ℚ (fun i : Fin n ↦
      exponentVector (a i.succ) - exponentVector (a 0)))
    {d e : Fin (n + 1) → ℕ} (ht : ∑ i, d i = ∑ i, e i)
    (hs : ∑ i, d i • a i = ∑ i, e i • a i) : d = e := by
  have h := Fintype.linearIndependent_iffₛ.mp ha
    (fun i ↦ (d i.succ : ℚ)) (fun i ↦ (e i.succ : ℚ)) (by rw [sum_diff, sum_diff, ht, hs])
  have h' (i : Fin n) : d i.succ = e i.succ := Nat.cast_injective (R := ℚ) (h i)
  funext i
  refine Fin.cases ?_ h' i
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at ht
  simp only [h', add_left_inj] at ht
  exact ht

end ComplexGeometry.Radial
