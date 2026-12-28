module

public import ComplexGeometry.Algebra.Affine.FixedPoint
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Complex.Basic

/-!
# Invariant real linear functionals of a free affine transformation
-/

public section

open Module

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A fixed-point-free affine transformation of the complex plane of
dimension two, with nontrivial determinant, fixes a complex line of
directions and moves along a complex line. -/
theorem finrank_range_sub_id_of_no_fixed_point (hE : finrank ℂ E = 2)
    (A : E →ₗ[ℂ] E) (b : E) (hf : ∀ x : E, A x + b ≠ x)
    (hd : LinearMap.det A ≠ 1) : finrank ℂ (LinearMap.range (A - LinearMap.id)) = 1 := by
  have hnz : A - LinearMap.id ≠ 0 := by
    intro he
    have hA : A = LinearMap.id := sub_eq_zero.mp he
    apply hd
    rw [hA, LinearMap.det_id]
  have hnonzero : LinearMap.range (A - LinearMap.id) ≠ ⊥ := by
    intro he
    apply hnz
    exact LinearMap.range_eq_bot.mp he
  have hpos : 0 < finrank ℂ (LinearMap.range (A - LinearMap.id)) := by
    exact Nat.pos_of_ne_zero (fun he ↦ hnonzero (Submodule.finrank_eq_zero.mp he))
  have htop : LinearMap.range (A - LinearMap.id) ≠ ⊤ := by
    intro he
    obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp he (-b)
    apply hf x
    change A x - x = -b at hx
    calc
      A x + b = A x - (A x - x) := by rw [hx]; simp
      _ = x := by abel
  have hlt : finrank ℂ (LinearMap.range (A - LinearMap.id)) < finrank ℂ E :=
    Submodule.finrank_lt htop
  omega

/-- The real dual of the quotient by the moved directions has dimension two. -/
theorem finrank_invariant_functionals_of_no_fixed_point (hE : finrank ℂ E = 2)
    (A : E →ₗ[ℂ] E) (b : E) (hf : ∀ x : E, A x + b ≠ x)
    (hd : LinearMap.det A ≠ 1) :
    finrank ℝ (((LinearMap.range (A - LinearMap.id)).restrictScalars ℝ).dualAnnihilator) = 2 := by
  have hR : finrank ℂ (LinearMap.range (A - LinearMap.id)) = 1 :=
    finrank_range_sub_id_of_no_fixed_point hE A b hf hd
  have hreal : finrank ℝ ((LinearMap.range (A - LinearMap.id)).restrictScalars ℝ) = 2 := by
    have he := finrank_real_of_complex (LinearMap.range (A - LinearMap.id))
    have heq := ((LinearMap.range (A - LinearMap.id)).restrictScalarsEquiv ℝ).restrictScalars ℝ
    rw [heq.finrank_eq]
    simpa [hR] using he
  have hEreal : finrank ℝ E = 4 := by
    simpa [hE] using finrank_real_of_complex E
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq
    ((LinearMap.range (A - LinearMap.id)).restrictScalars ℝ)
  omega

end ComplexGeometry
