module

public import ComplexGeometry.Algebra.Period.Area

/-!
# Action of rational matrices on complex period coefficients
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.PeriodKernel

open Module
open scoped ComplexConjugate

variable {I : Type} [Fintype I]

/-- Each column describes the image of a basis element. -/
def transform (M : I → I → ℚ) : (I → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun v i := ∑ j, (M i j : ℂ) * v j
  map_add' x y := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem transform_apply (M : I → I → ℚ) (v : I → ℂ) (i : I) :
    transform M v i = ∑ j, (M i j : ℂ) * v j := rfl

theorem transform_single [DecidableEq I] (M : I → I → ℚ) (i j : I) :
    transform M (Pi.single j 1) i = (M i j : ℂ) := by
  simp [transform_apply, Pi.single_apply]

theorem transform_conj (M : I → I → ℚ) (v : I → ℂ) :
    transform M (fun i ↦ conj (v i)) = fun j ↦ conj (transform M v j) := by
  ext j
  simp [transform_apply]

theorem periodArea_right_mul (Q : I → I → ℚ) (c : ℚ) (v : I → ℂ) :
    periodArea (fun i j ↦ Q i j * c) v = periodArea Q v * (c : ℝ) := by
  simp only [periodArea, Rat.cast_mul, Finset.sum_mul, mul_assoc]

theorem periodArea_sum {J : Type} [Fintype J] (q : J → I → I → ℚ) (v : I → ℂ) :
    periodArea (fun i j ↦ ∑ k, q k i j) v = ∑ k, periodArea (q k) v := by
  simp only [periodArea, Rat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

theorem periodArea_transform {M Q : I → I → ℚ} {a : ℚ}
    (h : ∀ i j, (∑ k, ∑ l, M k i * M l j * Q k l) = Q i j * a)
    (v : I → ℂ) : periodArea Q (transform M v) = periodArea Q v * (a : ℝ) := by
  rw [← periodArea_right_mul]
  simp_rw [← h]
  rw [periodArea_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [periodArea_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [periodArea_right_mul, periodArea_product]
  rfl

end ComplexGeometry.PeriodKernel
