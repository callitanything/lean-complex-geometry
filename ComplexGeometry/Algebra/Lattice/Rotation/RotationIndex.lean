module

public import ComplexGeometry.Surface.Bielliptic.Group.Type
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# The norm of one minus an elliptic rotation
-/

@[expose] public section

namespace ComplexGeometry

/-- The index of the difference of a nontrivial elliptic rotation and the identity. -/
def rotationIndex (n : ℕ) : ℕ :=
  if n = 2 then 4 else if n = 3 then 3 else if n = 4 then 2 else if n = 6 then 1 else 0

theorem norm_sq_rotation_sub_one {n : ℕ} {c : ℂ} (hc : IsPrimitiveRoot c n)
    (hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) : ‖c - 1‖ ^ 2 = (rotationIndex n : ℝ) := by
  have hu : ‖c‖ = 1 := hc.norm'_eq_one (by rcases hn with rfl | rfl | rfl | rfl <;> decide)
  have hnorm : c.re ^ 2 + c.im ^ 2 = 1 := by
    have hh := Complex.sq_norm c
    rw [hu] at hh
    simpa [Complex.normSq_apply, pow_two] using hh.symm
  have hnonreal (hn' : 2 < n) : c.im ≠ 0 := by
    intro hz
    have hc2 : c ^ 2 = 1 := by
      apply Complex.ext
      · simp only [pow_two, Complex.mul_re, hz, mul_zero, sub_zero, Complex.one_re]
        nlinarith
      · simp [pow_two, Complex.mul_im, hz]
    have hdiv := hc.dvd_of_pow_eq_one 2 hc2
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  have htarget : ‖c - 1‖ ^ 2 = c.re ^ 2 + c.im ^ 2 - 2 * c.re + 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero]
    ring
  rw [htarget]
  rcases hn with rfl | rfl | rfl | rfl
  · have hh := hc.isRoot_cyclotomic (by decide)
    have he : c + 1 = 0 := by simpa [Polynomial.cyclotomic_two, Polynomial.IsRoot.def] using hh
    have hre := congrArg Complex.re he
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    simp [rotationIndex]
    nlinarith
  · have hh := hc.isRoot_cyclotomic (by decide)
    have he : c ^ 2 + c + 1 = 0 := by
      simpa [Polynomial.cyclotomic_three, Polynomial.IsRoot.def] using hh
    have him := congrArg Complex.im he
    simp only [Complex.add_im, Complex.one_im, Complex.zero_im, pow_two, Complex.mul_im,
      add_zero] at him
    have hr : 2 * c.re + 1 = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_right (hnonreal (by decide))
      nlinarith
    simp [rotationIndex]
    nlinarith
  · have hne : c ^ 2 - 1 ≠ 0 := by
      intro hh
      have hd := hc.dvd_of_pow_eq_one 2 (sub_eq_zero.mp hh)
      norm_num at hd
    have he : c ^ 2 + 1 = 0 := by
      have hf : (c ^ 2 - 1) * (c ^ 2 + 1) = 0 := by
        calc
          _ = c ^ 4 - 1 := by ring
          _ = 0 := by rw [hc.pow_eq_one]; ring
      exact (mul_eq_zero.mp hf).resolve_left hne
    have him := congrArg Complex.im he
    simp only [Complex.add_im, Complex.one_im, Complex.zero_im, pow_two, Complex.mul_im,
      add_zero] at him
    have hr : c.re = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_right (hnonreal (by decide))
      nlinarith
    simp [rotationIndex]
    nlinarith
  · have hh := hc.isRoot_cyclotomic (by decide)
    have he : c ^ 2 - c + 1 = 0 := by
      simpa [Polynomial.cyclotomic_six, Polynomial.IsRoot.def] using hh
    have him := congrArg Complex.im he
    simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.zero_im, pow_two,
      Complex.mul_im, add_zero] at him
    have hr : 2 * c.re - 1 = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_right (hnonreal (by decide))
      nlinarith
    simp [rotationIndex]
    nlinarith

end ComplexGeometry
