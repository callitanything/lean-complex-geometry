module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.Algebra.Module.ZLattice.Basic
import ComplexGeometry.Algebra.Lattice.Rotation.EllipticRotation

/-!
# Gaussian and Eisenstein lattices for cyclic rotations
-/

public section

open scoped ComplexConjugate

namespace ComplexGeometry

private theorem integral_quadratic_lattice (ζ : ℂ) (hi : ζ.im ≠ 0) (a b : ℤ)
    (hq : ζ * ζ = (a : ℂ) + (b : ℂ) * ζ)
    (hc : conj ζ = (b : ℂ) - ζ) {n : ℕ} (hn : 0 < n) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      ζ ∈ L ∧ (1 : ℂ) ∈ L ∧ (∃ u ∈ L, u.im ≠ 0) ∧
      (∀ u ∈ L, ∀ v ∈ L, u * v ∈ L) ∧ (∀ u ∈ L, conj u ∈ L) ∧
      (∀ k : ℕ, (k : ℂ) / n ∈ L ↔ n ∣ k) := by
  classical
  let v : Fin 2 → ℂ := ![1, ζ]
  have hind : LinearIndependent ℝ v := by
    rw [linearIndependent_fin2]
    constructor
    · intro h
      have hh := congrArg Complex.im h
      simp [v] at hh
      exact hi hh
    · intro r h
      have hh := congrArg Complex.im h
      simp [v] at hh
      have hr : r = 0 := hh.resolve_right hi
      subst r
      simp [v] at h
  let B : Module.Basis (Fin 2) ℝ ℂ :=
    basisOfLinearIndependentOfCardEqFinrank' v hind (by simp [Complex.finrank_real_complex])
  let L := Submodule.span ℤ (Set.range B)
  have h1 : (1 : ℂ) ∈ L := Submodule.subset_span ⟨0, by simp [B, v]⟩
  have hz : ζ ∈ L := Submodule.subset_span ⟨1, by simp [B, v]⟩
  have hrot : ∀ z ∈ L, ζ * z ∈ L := by
    intro z hz'
    induction hz' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · simpa [B, v] using hz
      · have ha : (a : ℂ) ∈ L := by simpa using L.smul_mem a h1
        have hb : (b : ℂ) * ζ ∈ L := by simpa using L.smul_mem b hz
        simpa [B, v, hq] using L.add_mem ha hb
    | zero => simp
    | add x y hx hy ihx ihy => simpa [mul_add] using L.add_mem ihx ihy
    | smul c x hx ih => simpa [mul_zsmul, mul_assoc, mul_comm, mul_left_comm] using L.smul_mem c ih
  have hmul : ∀ u ∈ L, ∀ w ∈ L, u * w ∈ L := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · simp [B, v]
      · simpa [B, v] using hrot
    | zero => simp
    | add x y hx hy ihx ihy =>
      intro w hw
      simpa [add_mul] using L.add_mem (ihx w hw) (ihy w hw)
    | smul c x hx ih =>
      intro w hw
      simpa [zsmul_eq_mul, mul_assoc] using L.smul_mem c (ih w hw)
  have hconj : ∀ u ∈ L, conj u ∈ L := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · simpa [B, v] using h1
      · have hb : (b : ℂ) ∈ L := by simpa using L.smul_mem b h1
        simpa [B, v, hc] using L.sub_mem hb hz
    | zero => simp
    | add x y hx hy ihx ihy => simpa using L.add_mem ihx ihy
    | smul c x hx ih => simpa using L.smul_mem c ih
  have hfrac (k : ℕ) : (k : ℂ) / n ∈ L ↔ n ∣ k := by
    constructor
    · intro hk
      obtain ⟨t, ht⟩ := (B.mem_span_iff_repr_mem ℤ _).mp hk 0
      have hB : B 0 = 1 := by simp [B, v]
      have he : (k : ℂ) / n = ((k : ℝ) / n) • (1 : ℂ) := by
        simp [Algebra.smul_def]
      have hr : B.repr ((k : ℂ) / n) 0 = (k : ℝ) / n := by
        rw [he, ← hB, map_smul]
        simp
      rw [hr] at ht
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      have ht' : (k : ℝ) = (n : ℝ) * t := by
        apply (eq_div_iff hn0).mp at ht
        simpa [mul_comm] using ht.symm
      have ht'' : (k : ℤ) = (n : ℤ) * t := by exact_mod_cast ht'
      apply Int.ofNat_dvd.mp
      exact ⟨t, ht''⟩
    · rintro ⟨q, rfl⟩
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      have hq' : (q : ℂ) ∈ L := by simpa using L.nsmul_mem h1 q
      simpa [Nat.cast_mul, hn0] using hq'
  exact ⟨L, inferInstance, inferInstance, hz, h1, ⟨ζ, hz, hi⟩, hmul, hconj, hfrac⟩

theorem exists_integral_rotation {n : ℕ} (hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) :
    ∃ (ζ : ℂ) (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      IsPrimitiveRoot ζ n ∧ ζ ∈ L ∧ (1 : ℂ) ∈ L ∧
      (∃ u ∈ L, u.im ≠ 0) ∧ (∀ u ∈ L, ∀ v ∈ L, u * v ∈ L) ∧
      (∀ u ∈ L, conj u ∈ L) ∧ (∀ k : ℕ, (k : ℂ) / n ∈ L ↔ n ∣ k) := by
  rcases hn with rfl | rfl | rfl | rfl
  · obtain ⟨L, hd, hl, hI, h1, him, hmul, hconj, hfrac⟩ :=
      integral_quadratic_lattice Complex.I (by simp) (-1) 0 (by simp) (by simp) (n := 2) (by decide)
    refine ⟨-1, L, hd, hl, IsPrimitiveRoot.neg_one 0 (by norm_num), ?_, h1, him, hmul, hconj, hfrac⟩
    simpa using L.neg_mem h1
  · let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    have hp : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    have hq : ζ ^ 2 + ζ + 1 = 0 := by
      have h := hp.isRoot_cyclotomic (by decide)
      simpa [Polynomial.cyclotomic_three, Polynomial.IsRoot.def] using h
    have hi : ζ.im ≠ 0 := by
      intro hi
      have h := congrArg Complex.re hq
      simp [pow_two, Complex.mul_re, hi] at h
      nlinarith [sq_nonneg (ζ.re + 1 / 2)]
    have hquad : ζ * ζ = (-1 : ℂ) + (-1 : ℂ) * ζ := by
      linear_combination hq
    have hre : 2 * ζ.re = -1 := by
      have hh := congrArg Complex.im hq
      simp [pow_two, Complex.mul_im] at hh
      have hx : ζ.im * (2 * ζ.re + 1) = 0 := by nlinarith
      exact (mul_eq_zero.mp hx).resolve_left hi |> fun h => by linarith
    have hconj : conj ζ = (-1 : ℂ) - ζ := by
      apply Complex.ext
      · simp only [Complex.conj_re, Complex.sub_re, Complex.neg_re, Complex.one_re]
        linarith
      · simp
    obtain ⟨L, hd, hl, hz, h1, him, hmul, hc, hf⟩ :=
      integral_quadratic_lattice ζ hi (-1) (-1) (by simpa using hquad) (by simpa using hconj) (n := 3) (by decide)
    exact ⟨ζ, L, hd, hl, hp, hz, h1, him, hmul, hc, hf⟩
  · obtain ⟨L, hd, hl, hI, h1, him, hmul, hconj, hfrac⟩ :=
      integral_quadratic_lattice Complex.I (by simp) (-1) 0 (by simp) (by simp) (n := 4) (by decide)
    exact ⟨Complex.I, L, hd, hl, Complex.isPrimitiveRoot_I, hI, h1, him, hmul, hconj, hfrac⟩
  · let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 6)
    have hp : IsPrimitiveRoot ζ 6 := Complex.isPrimitiveRoot_exp 6 (by decide)
    have hq : ζ ^ 2 - ζ + 1 = 0 := by
      have h := hp.isRoot_cyclotomic (by decide)
      simpa [Polynomial.cyclotomic_six, Polynomial.IsRoot.def] using h
    have hi : ζ.im ≠ 0 := by
      intro hi
      have h := congrArg Complex.re hq
      simp [pow_two, Complex.mul_re, hi] at h
      nlinarith [sq_nonneg (ζ.re - 1 / 2)]
    have hquad : ζ * ζ = (-1 : ℂ) + (1 : ℂ) * ζ := by
      linear_combination hq
    have hre : 2 * ζ.re = 1 := by
      have hh := congrArg Complex.im hq
      simp [pow_two, Complex.mul_im] at hh
      have hx : ζ.im * (2 * ζ.re - 1) = 0 := by nlinarith
      exact (mul_eq_zero.mp hx).resolve_left hi |> fun h => by linarith
    have hconj : conj ζ = (1 : ℂ) - ζ := by
      apply Complex.ext
      · simp only [Complex.conj_re, Complex.sub_re, Complex.one_re]
        linarith
      · simp
    obtain ⟨L, hd, hl, hz, h1, him, hmul, hc, hf⟩ :=
      integral_quadratic_lattice ζ hi (-1) 1 (by simpa using hquad) (by simpa using hconj) (n := 6) (by decide)
    exact ⟨ζ, L, hd, hl, hp, hz, h1, him, hmul, hc, hf⟩

end ComplexGeometry
