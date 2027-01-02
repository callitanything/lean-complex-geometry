module

public import ComplexGeometry.Algebra.Character.InvariantCharacters
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Testing invariance on a single lift of a cyclic generator
-/

public section

open Function

namespace ComplexGeometry

variable {H G : Type*} [CommGroup H] [Group G]

/-- For an abelian subgroup with cyclic quotient, testing conjugation by
one lift of a generator suffices. -/
theorem mem_invariantCharacters_iff_generator (i : H →* G) (hi : Injective i)
    (a : G) (hn : ∀ x : H, ∃ y : H, a * i x = i y * a)
    (hg : ∀ g : G, ∃ (x : H) (n : ℕ), g = i x * a ^ n) (χ : RealCharacters H) :
    χ ∈ invariantCharacters i ↔ ∀ x y : H, a * i x = i y * a →
      χ (Additive.ofMul x) = χ (Additive.ofMul y) := by
  constructor
  · intro h x y hxy
    apply h x y a⁻¹
    simp only [inv_inv]
    exact (mul_inv_eq_iff_eq_mul).2 hxy
  · intro hgen
    have hpow (n : ℕ) : ∀ x y : H, a ^ n * i x = i y * a ^ n →
        χ (Additive.ofMul x) = χ (Additive.ofMul y) := by
      induction n with
      | zero =>
        intro x y hxy
        have he : i x = i y := by simpa using hxy
        rw [hi he]
      | succ n ih =>
        intro x y hxy
        obtain ⟨t, ht⟩ := hn x
        have he : a ^ n * i t * a = i y * a ^ n * a := by
          calc
            a ^ n * i t * a = a ^ n * (a * i x) := by rw [ht]; simp [mul_assoc]
            _ = i y * (a ^ n * a) := by simpa [pow_succ, mul_assoc] using hxy
            _ = i y * a ^ n * a := by simp [mul_assoc]
        exact (hgen x t ht).trans (ih t y (mul_right_cancel he))
    intro x y g hxy
    obtain ⟨k, n, rfl⟩ := hg g
    have hcomm : i x * i k = i k * i x := by rw [← map_mul, ← map_mul, mul_comm]
    have he : i x * (i k * a ^ n) = (i k * a ^ n) * i y := by
      calc
        i x * (i k * a ^ n) = (i k * a ^ n) *
            ((i k * a ^ n)⁻¹ * i x * (i k * a ^ n)) := by simp [mul_assoc]
        _ = (i k * a ^ n) * i y := by rw [hxy]
    have hp : a ^ n * i y = i x * a ^ n := by
      apply mul_left_cancel (a := i k)
      calc
        i k * (a ^ n * i y) = (i k * a ^ n) * i y := by simp [mul_assoc]
        _ = i x * (i k * a ^ n) := he.symm
        _ = i k * (i x * a ^ n) := by rw [← mul_assoc, hcomm, mul_assoc]
    exact (hpow n y x hp).symm

end ComplexGeometry
