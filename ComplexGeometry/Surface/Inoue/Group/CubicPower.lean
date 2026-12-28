module

public import ComplexGeometry.Surface.Inoue.Group.ComplexEigenbasis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Int

/-!
# Positive powers of the nonreal eigenvalues stay nonreal
-/

public section

namespace ComplexGeometry.InoueMatrix

private theorem trace_powers (d : InoueMatrix) (k : ℕ) :
    ((Matrix.trace (d.M ^ k) : ℤ) : ℂ) =
      (d.a : ℂ) ^ k + d.b ^ k + (starRingEnd ℂ d.b) ^ k := by
  let D := Matrix.diagonal d.values
  have he : d.mat ^ k * d.P = d.P * D ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, d.intertwine,
        Matrix.mul_assoc, pow_succ']
  have hinv : d.P⁻¹ * d.P = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp d.isUnit_P)
  have heq : Matrix.trace (d.mat ^ k) = Matrix.trace (D ^ k) := by
    have hh := congrArg Matrix.trace (congrArg (fun M => d.P⁻¹ * M) he)
    have hinv' : d.P * d.P⁻¹ = 1 := Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp d.isUnit_P)
    conv at hh => rhs; rw [← Matrix.mul_assoc, hinv, one_mul]
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hinv', Matrix.mul_one] at hh
    exact hh
  rw [show ((Matrix.trace (d.M ^ k) : ℤ) : ℂ) = Matrix.trace (d.mat ^ k) by
    change (Int.castRingHom ℂ) (Matrix.trace (d.M ^ k)) = _
    rw [AddMonoidHom.map_trace]
    change ((Int.castRingHom ℂ).mapMatrix (d.M ^ k)).trace = _
    rw [map_pow]
    rfl]
  rw [heq]
  simp [D, Matrix.diagonal_pow, Matrix.trace_diagonal, Fin.sum_univ_succ, values, add_assoc]

theorem nonreal_pow (d : InoueMatrix) {n : ℕ} (hn : 0 < n) : (d.b ^ n).im ≠ 0 := by
  intro hb
  let A : ℝ := d.a ^ n
  let B : ℝ := (d.b ^ n).re
  have hbreal : d.b ^ n = (B : ℂ) := by
    apply Complex.ext <;> simp [B, hb]
  have hA : 1 < A := one_lt_pow₀ d.expands hn.ne'
  have hbn : d.b ≠ 0 := fun he => d.nonreal (by rw [he]; simp)
  have hbnorm : 0 < ‖d.b‖ := norm_pos_iff.mpr hbn
  have ha : 0 < d.a := lt_trans zero_lt_one d.expands
  have hbnlt : ‖d.b‖ < 1 := by
    by_contra hh
    have hh' : 1 ≤ ‖d.b‖ := le_of_not_gt hh
    have hsq : 1 ≤ ‖d.b‖ ^ 2 := one_le_pow₀ hh'
    have hmul : d.a ≤ d.a * ‖d.b‖ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hsq ha.le]
    linarith [d.volume, d.expands]
  have hB0 : B ≠ 0 := by
    intro h
    have : d.b ^ n = 0 := by rw [hbreal, h]; simp
    exact pow_ne_zero _ hbn this
  have hB : |B| < 1 := by
    have hnorm : |B| = ‖d.b‖ ^ n := by
      rw [← norm_pow, hbreal, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact pow_lt_one₀ hbnorm.le hbnlt hn.ne'
  let s : ℕ → ℝ := fun k => A ^ k + 2 * B ^ k
  have hs (k : ℕ) : ∃ z : ℤ, (z : ℝ) = s k := by
    refine ⟨Matrix.trace (d.M ^ (n * k)), ?_⟩
    have hcb : (starRingEnd ℂ d.b) ^ n = (B : ℂ) := by
      rw [← map_pow, hbreal]
      simp
    have hh := congrArg Complex.re (trace_powers d (n * k))
    rw [pow_mul (d.a : ℂ) n k, pow_mul d.b n k,
      pow_mul (starRingEnd ℂ d.b) n k, hbreal, hcb] at hh
    simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.add_re,
      Complex.intCast_re] at hh
    dsimp [s, A]
    linarith
  obtain ⟨s1, hs1⟩ := hs 1
  obtain ⟨s2, hs2⟩ := hs 2
  obtain ⟨s3, hs3⟩ := hs 3
  let Δ : ℝ := 3 * s 2 - s 1 ^ 2
  let D : ℤ := 3 * s2 - s1 ^ 2
  let C : ℤ := 2 * (3 * s3 - s1 * s2) - D * s1
  have hD : (D : ℝ) = Δ := by simp [D, Δ, hs1, hs2]
  have hΔ : Δ = 2 * (A - B) ^ 2 := by dsimp [Δ, s]; ring
  have hC : (C : ℝ) = Δ * A := by
    simp only [C, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hs1, hs2, hs3, hD]
    dsimp [Δ, s]
    ring
  have hBlt : B < 1 := (abs_lt.mp hB).2
  have hAB : A - B ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_trans hBlt hA))
  have hΔ0 : Δ ≠ 0 := by rw [hΔ]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hAB)
  have hcoef : 2 * Δ * (B - A) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (by norm_num) hΔ0)
    exact sub_ne_zero.mpr (ne_of_lt (lt_trans hBlt hA))
  have htend : Filter.Tendsto (fun k : ℕ => 2 * Δ * (B - A) * B ^ k)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_iff.mpr hB).const_mul (2 * Δ * (B - A))
  have hevent : ∀ᶠ k : ℕ in Filter.atTop, |2 * Δ * (B - A) * B ^ k| < 1 :=
    (htend.eventually (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-1) 1 by norm_num))).mono
      (fun _ hk => abs_lt.mpr hk)
  obtain ⟨k, hk⟩ := hevent.exists
  obtain ⟨sk, hsk⟩ := hs k
  obtain ⟨sk1, hsk1⟩ := hs (k + 1)
  let z : ℤ := D * sk1 - C * sk
  have hz : (z : ℝ) = 2 * Δ * (B - A) * B ^ k := by
    simp only [z, Int.cast_sub, Int.cast_mul, hD, hC, hsk, hsk1]
    dsimp [s]
    rw [pow_succ, pow_succ, hΔ]
    ring
  rw [← hz] at hk
  have hz0 : z = 0 := by
    have hlo : (-1 : ℤ) < z := by exact_mod_cast (abs_lt.mp hk).1
    have hhi : z < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hk).2
    omega
  have hne : 2 * Δ * (B - A) * B ^ k ≠ 0 := mul_ne_zero hcoef (pow_ne_zero _ hB0)
  apply hne
  rw [← hz, hz0]
  simp

end ComplexGeometry.InoueMatrix
