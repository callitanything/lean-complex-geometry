module

import ComplexGeometry.Algebra.AbelianGroup.SecondGenerator
public import Mathlib.Analysis.Complex.Basic
public import ComplexGeometry.Algebra.AbelianGroup.IntegerBasisPair

/-!
# Changing a complementary integral generator with positive imaginary period
-/

public section

open Function

namespace ComplexGeometry

variable {G : Type*} [AddCommGroup G] {g d d' : G}
  (f : G →+ ℂ) (hg : f g = 1)

include hg

theorem IsIntegerBasisPair.change_second_of_im_pos (h : IsIntegerBasisPair g d)
    (h' : IsIntegerBasisPair g d') (hd : 0 < (f d).im) (hd' : 0 < (f d').im) :
    ∃ n : ℤ, d' = n • g + d := by
  obtain ⟨n, hn | hn⟩ := h.change_second h'
  · exact ⟨n, hn⟩
  · exfalso
    have hi : (f d').im = -(f d).im := by
      rw [hn, map_sub, map_zsmul, hg]
      simp
    rw [hi] at hd'
    exact (not_lt_of_ge (neg_nonpos.mpr hd.le)) hd'

theorem IsIntegerBasisPair.eq_of_period_eq (h : IsIntegerBasisPair g d)
    (h' : IsIntegerBasisPair g d') (hd : 0 < (f d).im) (he : f d' = f d) :
    d' = d := by
  have hd' : 0 < (f d').im := by rw [he]; exact hd
  obtain ⟨n, hn⟩ := h.change_second_of_im_pos f hg h' hd hd'
  have hc : (n : ℂ) = 0 := by
    have hh := he
    rw [hn, map_add, map_zsmul, hg] at hh
    simpa using (add_right_cancel (hh.trans (zero_add (f d)).symm))
  have hn0 : n = 0 := by exact_mod_cast hc
  simpa [hn0] using hn

end ComplexGeometry
