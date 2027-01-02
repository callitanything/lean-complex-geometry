module

public import ComplexGeometry.Surface.Bielliptic.Group.Data
import ComplexGeometry.Algebra.Lattice.Rotation.RotationLattice
public import ComplexGeometry.Surface.Bielliptic.Group.Type
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The fiber lattices and fixed translations for bi-elliptic actions
-/

public section

namespace ComplexGeometry.BiellipticData

variable {n m : ℕ} (d : BiellipticData n m)

theorem fiber_lattice (hn : 2 < n) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ z : ℂ, z ∈ d.fiber ↔ ∃ k l : ℤ, z = a * (k + l * d.c) := by
  have hu : ‖d.c‖ = 1 := d.primitive.norm'_eq_one (by omega)
  have hi : d.c.im ≠ 0 := by
    intro hzero
    have hc2 : d.c ^ 2 = 1 := by
      have hh := Complex.sq_norm d.c
      rw [hu] at hh
      simp only [Complex.normSq_apply, hzero, mul_zero, add_zero, one_pow] at hh
      apply Complex.ext
      · simp only [pow_two, Complex.mul_re, hzero, mul_zero, sub_zero, Complex.one_re]
        nlinarith
      · simp [pow_two, Complex.mul_im, hzero]
    have hdiv := d.primitive.dvd_of_pow_eq_one 2 hc2
    have hnle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  exact exists_homothety_of_rotation d.fiber hu hi d.preserves

include d in
theorem period_dvd {p l : ℕ} (hp : 1 < p) (hl : 0 < l) (hn : n = p * l) : m ∣ p := by
  classical
  have hne : d.c ^ l ≠ 1 := by
    intro he
    have hdiv := d.primitive.dvd_of_pow_eq_one l he
    have hle := Nat.le_of_dvd hl hdiv
    rw [hn] at hle
    nlinarith
  have hpow : (d.c ^ l) ^ p = 1 := by
    rw [← pow_mul, mul_comm l p, ← hn]
    exact d.primitive.pow_eq_one
  have horbit (k : ℕ) : d.c ^ k * d.v - d.v ∈ d.fiber := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := d.fiber.add_mem (d.preserves _ ih) d.fixed
      have he : d.c * (d.c ^ k * d.v - d.v) + (d.c * d.v - d.v) =
          d.c ^ (k + 1) * d.v - d.v := by rw [pow_succ]; ring
      rwa [he] at hh
  have hsum : (∑ k ∈ Finset.range p, (d.c ^ (l * k) * d.v - d.v)) ∈ d.fiber :=
    d.fiber.sum_mem (fun k _ ↦ horbit (l * k))
  have hgeom : (∑ k ∈ Finset.range p, (d.c ^ l) ^ k) = 0 := by
    rw [geom_sum_eq hne, hpow, sub_self, zero_div]
  have heq : (∑ k ∈ Finset.range p, (d.c ^ (l * k) * d.v - d.v)) = -(p • d.v) := by
    simp [pow_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hgeom]
  apply (d.period p).mp
  have hh := d.fiber.neg_mem hsum
  simpa [heq] using hh

include d in
theorem type_of_rotation (hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) : BiellipticType n m := by
  unfold BiellipticType
  rcases hn with hn | hn | hn | hn
  · have hd := d.period_dvd (p := 2) (l := 1) (by decide) (by decide) (by omega)
    have hb := Nat.le_of_dvd (by decide : 0 < 2) hd
    left
    refine ⟨hn, ?_⟩
    have hp := d.positive
    omega
  · have hd := d.period_dvd (p := 3) (l := 1) (by decide) (by decide) (by omega)
    have hb := Nat.le_of_dvd (by decide : 0 < 3) hd
    right; left
    refine ⟨hn, ?_⟩
    have hp := d.positive
    interval_cases m <;> norm_num at *
  · have hd := d.period_dvd (p := 2) (l := 2) (by decide) (by decide) (by omega)
    have hb := Nat.le_of_dvd (by decide : 0 < 2) hd
    right; right; left
    refine ⟨hn, ?_⟩
    have hp := d.positive
    omega
  · have hd2 := d.period_dvd (p := 2) (l := 3) (by decide) (by decide) (by omega)
    have hd3 := d.period_dvd (p := 3) (l := 2) (by decide) (by decide) (by omega)
    have hb := Nat.le_of_dvd (by decide : 0 < 2) hd2
    right; right; right
    refine ⟨hn, ?_⟩
    have hp := d.positive
    interval_cases m <;> norm_num at *

end ComplexGeometry.BiellipticData
