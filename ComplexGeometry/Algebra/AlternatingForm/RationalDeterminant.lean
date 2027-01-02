module

import ComplexGeometry.Algebra.AlternatingForm.IntegralTriple
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Rat.Defs

/-!
# Rational determinants on a free abelian group of rank three
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

/-- Decompose the alternating form while retaining explicit values
witnessing independence of the two rational characters. -/
theorem exists_rational_determinant_three
    (B : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℚ)
    (h : ∀ x y z, B x (y + z) = B x y + B x z) (hs : ∀ x y, B x y = - B y x)
    {i j : Fin 3} (hn : B (Pi.single i 1) (Pi.single j 1) ≠ 0) :
    ∃ x y : (Fin 3 → ℤ) →+ ℚ,
      x (Pi.single i 1) = 0 ∧ y (Pi.single i 1) ≠ 0 ∧
      x (Pi.single j 1) ≠ 0 ∧ y (Pi.single j 1) = 0 ∧
      ∀ v w, x v * y w - x w * y v = B v w := by
  let e : Fin 3 → Fin 3 → ℤ := fun k ↦ Pi.single k 1
  let d := B (e i) (e j)
  have hd : d ≠ 0 := hn
  have hz (v) : B v v = 0 := by linarith only [hs v v]
  let x := AddMonoidHom.mk' (B (e i)) (h (e i))
  let y := AddMonoidHom.mk' (fun v ↦ B (e j) v / d)
    (fun v w ↦ by rw [h,add_div])
  refine ⟨x,y,hz _,?_,hn,?_,fun v w ↦ ?_⟩
  · change B (e j) (e i) / d ≠ 0
    rw [hs (e j) (e i)]
    exact div_ne_zero (neg_ne_zero.mpr hn) hd
  · change B (e j) (e j) / d = 0
    rw [hz,zero_div]
  · change B (e i) v * (B (e j) w / d) - B (e i) w * (B (e j) v / d) = _
    rw [← mul_div_assoc,← mul_div_assoc,← sub_div,
      alternating_minor_integral_three B h hs i j v w]
    exact mul_div_cancel_left₀ (B v w) hd

end ComplexGeometry
