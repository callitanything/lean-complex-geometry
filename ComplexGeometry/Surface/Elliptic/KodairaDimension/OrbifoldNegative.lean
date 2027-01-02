module

import Mathlib.Data.List.Sort
import Mathlib.Tactic.IntervalCases
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.OrbifoldDegree

/-! # Negative orbifold degree and spherical multiplicities -/

@[expose] public noncomputable section
namespace ComplexGeometry

private theorem inverse_le_of_nat_le {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    (1 : ℚ) / m ≤ 1 / k := by
  apply one_div_le_one_div_of_le
  · exact_mod_cast hk
  · exact_mod_cast hkm

/-- Negative degree permits at most three multiplicities. -/
theorem orbifoldDegree_zero_negative_length {ms : List ℕ}
    (hm : ∀ m ∈ ms, 2 ≤ m) (hneg : orbifoldDegree 0 ms < 0) : ms.length ≤ 3 := by
  have hsum : (ms.length : ℚ) / 2 ≤ (ms.map fun (m : ℕ) ↦ 1 - 1 / (m : ℚ)).sum := by
    clear hneg
    induction ms with
    | nil => simp
    | cons a as ih =>
      have ha : 2 ≤ a := hm a (by simp)
      have ha' : (1 : ℚ) / a ≤ 1 / 2 := inverse_le_of_nat_le (by decide) ha
      have ht := ih (fun m hx ↦ hm m (by simp [hx]))
      simp only [List.length_cons,Nat.cast_succ,List.map_cons,List.sum_cons]
      linarith
  have hlength : (ms.length : ℚ) < 4 := by
    simp only [orbifoldDegree,Nat.cast_zero,zero_sub] at hneg
    linarith
  have hn : ms.length < 4 := by exact_mod_cast hlength
  omega

/-- The ordered triples with negative degree. -/
theorem orbifoldDegree_zero_negative_ordered_triple (a b c : ℕ)
    (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    orbifoldDegree 0 [a,b,c] < 0 ↔ a = 2 ∧ (b = 2 ∨ b = 3 ∧ c ≤ 5) := by
  have hb : 2 ≤ b := by omega
  have hc : 2 ≤ c := by omega
  constructor
  · intro h
    have hrec : (1 : ℚ) < 1 / (a : ℚ) + 1 / b + 1 / c := by
      norm_num [orbifoldDegree] at h ⊢
      linarith
    have ha2 : a = 2 := by
      by_contra hn
      have ha3 : 3 ≤ a := by omega
      have hra := inverse_le_of_nat_le (k := 3) (m := a) (by decide) ha3
      have hrb := inverse_le_of_nat_le (k := 3) (m := b) (by decide) (by omega)
      have hrc := inverse_le_of_nat_le (k := 3) (m := c) (by decide) (by omega)
      linarith
    subst a
    have hb3 : b ≤ 3 := by
      by_contra hn
      have hrb := inverse_le_of_nat_le (k := 4) (m := b) (by decide) (by omega)
      have hrc := inverse_le_of_nat_le (k := 4) (m := c) (by decide) (by omega)
      norm_num at hrec hrb hrc
      linarith
    refine ⟨rfl,?_⟩
    rcases (show b = 2 ∨ b = 3 by omega) with rfl | rfl
    · exact .inl rfl
    · right
      refine ⟨rfl,?_⟩
      by_contra hn
      have hrc := inverse_le_of_nat_le (k := 6) (m := c) (by decide) (by omega)
      norm_num at hrec hrc
      linarith
  · rintro ⟨rfl,h⟩
    rcases h with rfl | ⟨rfl,hc5⟩
    · have hp : (0 : ℚ) < 1 / c := by positivity
      simp only [one_div] at hp
      norm_num [orbifoldDegree, one_div]
      linarith
    · have hc3 : 3 ≤ c := hbc
      interval_cases c <;> norm_num [orbifoldDegree]

/-- A negative degree with three entries has a spherical triple, up to permutation. -/
theorem orbifoldDegree_zero_negative_cases {ms : List ℕ}
    (hm : ∀ m ∈ ms, 2 ≤ m) (hneg : orbifoldDegree 0 ms < 0) :
    ms.length ≤ 2 ∨ (∃ k, 2 ≤ k ∧ ms.Perm [2,2,k]) ∨
      ms.Perm [2,3,3] ∨ ms.Perm [2,3,4] ∨ ms.Perm [2,3,5] := by
  have hlen := orbifoldDegree_zero_negative_length hm hneg
  by_cases hsmall : ms.length ≤ 2
  · exact .inl hsmall
  have hthree : ms.length = 3 := by omega
  let sorted := ms.mergeSort (· ≤ ·)
  have hp : sorted.Perm ms := List.mergeSort_perm ms (· ≤ ·)
  have hsort : sorted.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) ms
  have hlen' : sorted.length = 3 := hp.length_eq.trans hthree
  obtain ⟨a,b,c,he⟩ := List.length_eq_three.mp hlen'
  rw [he] at hp hsort
  have hab : a ≤ b := (List.pairwise_cons.mp hsort).1 b (by simp)
  have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 c (by simp)
  have ha : 2 ≤ a := hm a (hp.mem_iff.mp (by simp))
  have hc : 2 ≤ c := hm c (hp.mem_iff.mp (by simp))
  have hn : orbifoldDegree 0 [a,b,c] < 0 := by
    have hsum := (hp.map (fun m : ℕ ↦ 1 - 1 / (m : ℚ))).sum_eq
    simp only [orbifoldDegree] at hneg ⊢
    rw [hsum]
    exact hneg
  obtain ⟨rfl,hcases⟩ := (orbifoldDegree_zero_negative_ordered_triple a b c ha hab hbc).mp hn
  rcases hcases with rfl | ⟨rfl,hc5⟩
  · exact .inr (.inl ⟨c,hc,hp.symm⟩)
  · have hc3 : 3 ≤ c := hbc
    interval_cases c
    · exact .inr (.inr (.inl hp.symm))
    · exact .inr (.inr (.inr (.inl hp.symm)))
    · exact .inr (.inr (.inr (.inr hp.symm)))

end ComplexGeometry
