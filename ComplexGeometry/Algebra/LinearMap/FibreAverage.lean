module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Averaging a complex function over finite fibres
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

variable {X Y : Type*} {p : X → Y} {d : ℕ}
  (a : ∀ y, Fin d ≃ {x : X // p x = y})

/-- The normalized trace of a complex function under a map with
enumerated finite fibres. -/
def fibreAverage (g : X → ℂ) (y : Y) : ℂ :=
  (∑ i, g (a y i).val) / d

theorem fibreAverage_eq (g : X → ℂ) (y : Y) (e : Fin d ≃ {x : X // p x = y}) :
    fibreAverage a g y = (∑ i, g (e i).val) / d := by
  unfold fibreAverage
  congr 1
  simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using
    (((a y).trans e.symm).sum_comp (fun i ↦ g (e i).val))

theorem fibreAverage_sub_eq (hd : 0 < d) {g h : X → ℂ} {y : Y} {z : ℂ}
    (he : ∀ x, p x = y → g x - h x = z) :
    fibreAverage a g y - fibreAverage a h y = z := by
  unfold fibreAverage
  rw [← sub_div, ← Finset.sum_sub_distrib]
  have heq : (∑ i, (g (a y i).val - h (a y i).val)) = (d : ℂ) * z := by
    simp only [he _ (a y _).property, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [heq]
  have hne : (d : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  exact mul_div_cancel_left₀ z hne

end ComplexGeometry
