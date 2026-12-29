module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Padding a finite box of exponents to one total degree
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

/-- Use the zeroth exponent to fill up the chosen total degree. -/
theorem exists_homogeneous_box_with_tail (k n D : ℕ) (hD : k * n ≤ D) :
    ∃ u : (Fin k → Fin (n + 1)) → Fin (k + 1) → ℕ,
      Injective u ∧ (∀ w, ∑ i, u w i = D) ∧ ∀ w i, u w i.succ = (w i).val := by
  let u (w : Fin k → Fin (n + 1)) : Fin (k + 1) → ℕ :=
    Fin.cons (D - ∑ i, (w i).val) (fun j ↦ (w j).val)
  refine ⟨u, ?_, fun w ↦ ?_, by simp [u]⟩
  · intro v w h
    funext i
    exact Fin.ext (by simpa [u] using congrFun h i.succ)
  have h : ∑ i, (w i).val ≤ D := by
    refine le_trans (Finset.sum_le_sum (g := fun _ ↦ n)
      fun i _ ↦ Nat.le_of_lt_succ (w i).isLt) ?_
    simpa using hD
  rw [Fin.sum_univ_succ]
  simp [u, Nat.sub_add_cancel h]

theorem exists_homogeneous_box (k n D : ℕ) (hD : k * n ≤ D) :
    ∃ u : (Fin k → Fin (n + 1)) → Fin (k + 1) → ℕ,
      Injective u ∧ ∀ w, ∑ i, u w i = D := by
  obtain ⟨u, hi, hs, _⟩ := exists_homogeneous_box_with_tail k n D hD
  exact ⟨u, hi, hs⟩

end ComplexGeometry
