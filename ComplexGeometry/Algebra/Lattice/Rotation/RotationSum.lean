module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Averaging a period along a finite planar rotation
-/

@[expose] public section

open scoped BigOperators

namespace ComplexGeometry

theorem horizontal_multiple_mem_of_rotation (L : Submodule ℤ (ℂ × ℂ))
    {c : ℂ} {n : ℕ} (hc : c ≠ 1) (hpow : c ^ n = 1)
    (hrot : ∀ x ∈ L, (x.1, c * x.2) ∈ L) (x : ℂ × ℂ) (hx : x ∈ L) :
    (n • x.1, (0 : ℂ)) ∈ L := by
  have horbit (k : ℕ) : (x.1, c ^ k * x.2) ∈ L := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      have h := hrot _ ih
      simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h
  have hsum : (∑ k ∈ Finset.range n, (x.1, c ^ k * x.2)) ∈ L :=
    L.sum_mem (fun k _ ↦ horbit k)
  have hgeom : (∑ k ∈ Finset.range n, c ^ k) = 0 := by
    rw [geom_sum_eq hc, hpow, sub_self, zero_div]
  have heq : (∑ k ∈ Finset.range n, (x.1, c ^ k * x.2)) = (n • x.1, 0) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, ← Finset.sum_mul, hgeom]
  simpa only [heq] using hsum

end ComplexGeometry
