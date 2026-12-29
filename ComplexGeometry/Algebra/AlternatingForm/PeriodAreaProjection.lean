module

public import ComplexGeometry.Algebra.AlternatingForm.RationalDeterminant
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Project a nonzero real period area to a rational determinant
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open scoped ComplexConjugate

/-- The functional is purely additive. It will be applied only to
locally constant cochains, so it requires no continuity. -/
theorem exists_rational_period_area (φ : (Fin 3 → ℤ) →+ ℂ)
    {i j : Fin 3} (hij : (φ (Pi.single j 1) * conj (φ (Pi.single i 1))).im ≠ 0)
    {a : ℝ} (ha : a ≠ 0) :
    ∃ (l : ℝ →+ ℚ) (x y : (Fin 3 → ℤ) →+ ℚ),
      x (Pi.single i 1) = 0 ∧ y (Pi.single i 1) ≠ 0 ∧
      x (Pi.single j 1) ≠ 0 ∧ y (Pi.single j 1) = 0 ∧
      ∀ v w, x v * y w - x w * y v = l (a * (φ w * conj (φ v)).im) := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ (mul_ne_zero ha hij)
  let B (v w : Fin 3 → ℤ) := f (a * (φ w * conj (φ v)).im)
  have h (v w u) : B v (w + u) = B v w + B v u := by
    simp only [B,map_add,add_mul,Complex.add_im,mul_add]
  have hs (v w) : B v w = -B w v := by
    have he : (φ w * conj (φ v)).im = -(φ v * conj (φ w)).im := by
      simp only [Complex.mul_im,Complex.conj_im,Complex.conj_re]
      ring
    unfold B
    rw [he,mul_neg,map_neg]
  exact ⟨f.toAddMonoidHom,exists_rational_determinant_three B h hs (i := i) (j := j) hf⟩

end ComplexGeometry
