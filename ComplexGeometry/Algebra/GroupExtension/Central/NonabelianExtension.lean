module

public import ComplexGeometry.Algebra.GroupExtension.Central.CentralPowers
public import Mathlib.GroupTheory.Index

/-!
# Noncommutativity in finite-index subgroups of a central extension
-/

public section

open Function
open scoped commutatorElement

namespace ComplexGeometry

theorem noncommutative_of_central_finiteIndex
    {G H A : Type*} [Group G] [Group H] [CommGroup A] (p : G →* A)
    (hc : p.ker ≤ Subgroup.center G) (h : commutator G ≠ ⊥)
    (ht : ∀ x ∈ p.ker, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1)
    (i : H →* G) (hf : i.range.FiniteIndex) : ¬IsMulCommutative H := by
  let : i.range.FiniteIndex := hf
  let n := i.range.index.factorial
  obtain ⟨x, y, hxy⟩ := exists_ne_one_commutator_pow p hc h ht (Nat.factorial_pos _)
  have hmem (z : G) : z ^ n ∈ i.range :=
    i.range.pow_mem_of_index_ne_zero_of_dvd i.range.index_ne_zero z
      (fun _ hm hm' ↦ Nat.dvd_factorial hm hm')
  obtain ⟨a, ha⟩ := hmem x
  obtain ⟨b, hb⟩ := hmem y
  intro hcomm
  apply hxy
  rw [← ha, ← hb, ← map_commutatorElement]
  rw [commutatorElement_eq_one_iff_commute.mpr (isMulCommutative_iff.mp hcomm a b), map_one]

end ComplexGeometry
