module

import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Periods of a rotation and a vertical translation on a shear quotient
-/

public section

open scoped ComplexConjugate

namespace ComplexGeometry

theorem shear_rotation_period (L : Submodule ℤ ℂ)
    (h₁ : (1 : ℂ) ∈ L) (hm : ∀ u ∈ L, ∀ v ∈ L, u * v ∈ L)
    (hc : ∀ u ∈ L, conj u ∈ L) {n : ℕ}
    (hf : ∀ k : ℕ, (k : ℂ) / n ∈ L ↔ n ∣ k)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ n) (hζ : ζ ∈ L) (k : ℕ) (z : ℂ) :
    (ζ ^ k * z - z ∈ L ∧
      (k : ℂ) / n - (n : ℂ) * conj (ζ ^ k * z - z) * z ∈ L) ↔ n ∣ k := by
  classical
  constructor
  · rintro ⟨hd, hv⟩
    by_contra hk
    let a := ζ ^ k
    have hzpow (j : ℕ) : ζ ^ j ∈ L := by
      induction j with
      | zero => simpa using h₁
      | succ j ih =>
        rw [pow_succ]
        exact hm _ ih _ hζ
    have ha : a ∈ L := hzpow k
    have ha1 : a ≠ 1 := fun h ↦ hk ((hz.pow_eq_one_iff_dvd k).mp h)
    have han : a ^ n = 1 := by
      dsimp [a]
      rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have hsum : (∑ j ∈ Finset.range n, a ^ j) = 0 := by
      have h := geom_sum_mul a n
      rw [han, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ha1)
    have hdiff (j : ℕ) : a ^ j * z - z ∈ L := by
      induction j with
      | zero => simp
      | succ j ih =>
        have h := L.add_mem (hm _ ha _ ih) hd
        convert h using 1; dsimp [a] at *; rw [pow_succ]; ring
    have htotal : (∑ j ∈ Finset.range n, (a ^ j * z - z)) ∈ L :=
      L.sum_mem (fun j _ ↦ hdiff j)
    have htotal_eq : (∑ j ∈ Finset.range n, (a ^ j * z - z)) = -(n : ℂ) * z := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
      simp
    have hnz : (n : ℂ) * z ∈ L := by
      have h := L.neg_mem htotal
      rw [htotal_eq] at h
      simpa using h
    have ht : (n : ℂ) * conj (ζ ^ k * z - z) * z ∈ L := by
      have h := hm _ (hc _ hd) _ hnz
      convert h using 1; ring
    have hfrac : (k : ℂ) / n ∈ L := by
      have h := L.add_mem hv ht
      convert h using 1; ring
    exact hk ((hf k).mp hfrac)
  · intro hk
    have ha : ζ ^ k = 1 := (hz.pow_eq_one_iff_dvd k).mpr hk
    constructor
    · simp [ha]
    · simpa [ha] using (hf k).mpr hk

end ComplexGeometry
