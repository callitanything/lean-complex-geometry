module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A lower estimate on the support of a graded system
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

/-- Choose the least occupied degree in each occupied residue class. -/
theorem exists_bound_on_support {P : ℕ → ℕ} {k d : ℕ} (hd : 0 < d)
    (h : ∀ n, (n + 1) ^ k ≤ P (d * n))
    (ha : ∀ i j, 0 < P i → 0 < P j → P j ≤ P (i + j)) :
    ∃ B : ℕ, 0 < B ∧ ∀ m, 0 < P m → (m + 1) ^ k ≤ B * P m := by
  classical
  let S := {i : Fin d // ∃ m, 0 < P m ∧ m % d = i.val}
  let r (i : S) := Nat.find i.property
  obtain ⟨R, hR⟩ := (Set.finite_range r).bddAbove
  refine ⟨(R + d + 1) ^ k, by positivity, fun m hm ↦ ?_⟩
  let i : S := ⟨⟨m % d, Nat.mod_lt m hd⟩, m, hm, rfl⟩
  have hr : 0 < P (r i) ∧ r i % d = m % d := Nat.find_spec i.property
  have hi : r i ≤ m := Nat.find_min' i.property ⟨hm, rfl⟩
  obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' hi (n := d)).mp hr.2
  have he : m = r i + d * n := by omega
  have hw : m + 1 ≤ (R + d + 1) * (n + 1) := by
    have : r i ≤ R := hR (mem_range_self i)
    nlinarith
  apply (Nat.pow_le_pow_left hw k).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ ((h n).trans (by
    rw [he]
    exact ha _ _ hr.1 ((show 0 < (n + 1) ^ k by positivity).trans_le (h n))))

/-- Compare the exponent of a lower bound on a progression with the exponent
of an upper bound valid in every degree. -/
theorem exponent_le_of_growth {p q d C : ℕ}
    (h : ∀ n : ℕ, (n + 1) ^ p ≤ C * (d * n + 1) ^ q) : p ≤ q := by
  by_contra! hlt
  let n := C * (d + 1) ^ q
  have hx : d * n + 1 ≤ (d + 1) * (n + 1) := by nlinarith
  have he : (n + 1) ^ (q + 1) ≤ n * (n + 1) ^ q := calc
    _ ≤ (n + 1) ^ p := Nat.pow_le_pow_right (by omega) hlt
    _ ≤ C * (d * n + 1) ^ q := h n
    _ ≤ C * ((d + 1) * (n + 1)) ^ q :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left hx q)
    _ = n * (n + 1) ^ q := by rw [mul_pow, ← mul_assoc]
  rw [pow_succ'] at he
  exact (Nat.lt_succ_self n).not_ge (Nat.le_of_mul_le_mul_right he (by positivity))

end ComplexGeometry
