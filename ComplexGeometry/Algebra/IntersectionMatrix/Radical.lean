module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

/-!
# The radical of a nonpositive integral form
-/

@[expose] public noncomputable section

namespace ComplexGeometry.IntersectionMatrix

open Matrix

private theorem slope_zero {a b : ℤ} (h : ∀ n : ℤ, b + n * a ≤ 0) : a = 0 := by
  have hb : b ≤ 0 := by simpa using h 0
  have hp : 0 < 1 - b := by omega
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hu := h (-(1 - b))
    have := mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) hp.le
    rw [neg_mul] at hu
    omega
  · exact ha
  have hu := h (1 - b)
  have := mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) hp.le
  omega

/-- No connectivity or nonzero weight assumption is required. -/
theorem dotProduct_eq_zero_of_nonpos {I : Type*} [Fintype I] {Q : Matrix I I ℤ}
    (hs : Q.IsSymm) (hn : ∀ x, x ⬝ᵥ Q *ᵥ x ≤ 0)
    {x : I → ℤ} (hx : x ⬝ᵥ Q *ᵥ x = 0) (y : I → ℤ) :
    y ⬝ᵥ Q *ᵥ x = 0 := by
  have he : x ⬝ᵥ Q *ᵥ y = y ⬝ᵥ Q *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm]
  have hz : y ⬝ᵥ Q *ᵥ x + y ⬝ᵥ Q *ᵥ x = 0 := by
    apply slope_zero (b := y ⬝ᵥ Q *ᵥ y)
    intro n
    have hh := hn (y + n • x)
    rw [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_smul, dotProduct_smul, hx, he] at hh
    simpa only [smul_eq_mul, mul_zero, add_zero, mul_add, add_assoc] using hh
  omega

end ComplexGeometry.IntersectionMatrix
