module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Small excess in a finite sum of positive integers
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {I : Type*} {s : Finset I} {f : I → ℕ} (hp : ∀ i ∈ s, 0 < f i)

include hp

/-- Equality in the lower bound for a sum of positive integers. -/
theorem all_eq_one_of_sum_le_card (h : ∑ i ∈ s, f i ≤ s.card) :
    ∀ i ∈ s, f i = 1 := by
  have hle : (∑ i ∈ s, 1) ≤ ∑ i ∈ s, f i :=
    Finset.sum_le_sum (fun i hi ↦ hp i hi)
  have heq : (∑ i ∈ s, 1) = ∑ i ∈ s, f i := by
    apply le_antisymm hle
    simpa using h
  have hh := (Finset.sum_eq_sum_iff_of_le (fun i hi ↦ hp i hi)).mp heq
  intro i hi
  exact (hh i hi).symm

/-- Excess one is accounted for by precisely one summand. -/
theorem exists_two_of_sum_eq_card_add_one (h : ∑ i ∈ s, f i = s.card + 1) :
    ∃ i ∈ s, f i = 2 ∧ ∀ j ∈ s, j ≠ i → f j = 1 := by
  classical
  have hex : ∃ i ∈ s, f i ≠ 1 := by
    by_contra hn
    have he : ∀ i ∈ s, f i = 1 := by
      simpa only [not_exists, not_and, not_not] using hn
    have hs : (∑ i ∈ s, f i) = s.card := by
      simpa using Finset.sum_congr rfl he
    omega
  obtain ⟨i, hi, hne⟩ := hex
  have hrest : (s.erase i).card ≤ ∑ j ∈ s.erase i, f j := by
    simpa using (Finset.sum_le_sum (s := s.erase i) (f := fun _ ↦ 1) (g := f)
      (fun j hj ↦ hp j (Finset.mem_of_mem_erase hj)))
  have hsum := s.sum_erase_add f hi
  have hcard := Finset.card_erase_of_mem hi
  have htwo : f i = 2 := by
    have hi' := hp i hi
    omega
  have hsmall : (∑ j ∈ s.erase i, f j) ≤ (s.erase i).card := by omega
  refine ⟨i, hi, htwo, ?_⟩
  intro j hj hji
  exact all_eq_one_of_sum_le_card (s := s.erase i)
    (fun k hk ↦ hp k (Finset.mem_of_mem_erase hk)) hsmall j (Finset.mem_erase.mpr ⟨hji, hj⟩)

end ComplexGeometry
