module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# A common positive multiple for finitely many classes in an image
-/

public section

open Function

namespace ComplexGeometry

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {ι : Type*} [Finite ι]

theorem exists_common_positive_multiple (f : A →+ B) (α : ι → B)
    (h : ∀ i, ∃ (n : ℕ) (_ : 0 < n) (x : A), f x = n • α i) :
    ∃ (n : ℕ) (_ : 0 < n) (x : ι → A), ∀ i, f (x i) = n • α i := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose n hn x hx using h
  let N : ℕ := ∏ i, n i
  have hN : 0 < N := by
    apply Nat.pos_of_ne_zero
    change (∏ i, n i) ≠ 0
    exact (Finset.prod_ne_zero_iff (s := Finset.univ) (f := n)).mpr (fun i _ ↦ (hn i).ne')
  have hdiv (i : ι) : n i ∣ N := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  choose k hk using hdiv
  refine ⟨N, hN, fun i ↦ k i • x i, ?_⟩
  intro i
  rw [map_nsmul, hx, ← mul_nsmul]
  rw [hk i, mul_comm]

end ComplexGeometry
