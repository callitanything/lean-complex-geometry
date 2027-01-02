module

import ComplexGeometry.Algebra.Lattice.Complex.PositivePeriod
import ComplexGeometry.Analysis.HalfPlane.PeriodExponential
public import ComplexGeometry.Algebra.AbelianGroup.IntegerBasisPair
public import ComplexGeometry.Analysis.HalfPlane.UpperDisc
import ComplexGeometry.Algebra.AbelianGroup.SecondGenerator

/-!
# Recovering a complementary generator from a period ratio
-/

public section

open Function

namespace ComplexGeometry

variable {G : Type*} [AddCommGroup G] {g d d' : G}
  (f : G →+ ℂ) (hg : f g = 1)

include hg

theorem IsIntegerBasisPair.q_eq_of_im_pos (h : IsIntegerBasisPair g d)
    (h' : IsIntegerBasisPair g d') (hd : 0 < (f d).im) (hd' : 0 < (f d').im) :
    UpperDisc.q (f d) = UpperDisc.q (f d') := by
  obtain ⟨n, hn⟩ := h.change_second_of_im_pos f hg h' hd hd'
  apply (UpperDisc.q_eq_iff_of_im_pos hd hd').2
  refine ⟨n, ?_⟩
  rw [hn, map_add, map_zsmul, hg]
  simp

theorem IsIntegerBasisPair.existsUnique_of_q_eq (h : IsIntegerBasisPair g d)
    (hd : 0 < (f d).im) {τ : ℂ} (hτ : 0 < τ.im) (hq : UpperDisc.q (f d) = UpperDisc.q τ) :
    ∃! x, IsIntegerBasisPair g x ∧ f x = τ := by
  obtain ⟨n, hn⟩ := (UpperDisc.q_eq_iff_of_im_pos hd hτ).1 hq
  let x := n • g + d
  have hx : IsIntegerBasisPair g x := h.add_left_multiple n
  have he : f x = τ := by
    rw [hn]
    simp [x, hg]
  refine ⟨x, ⟨hx, he⟩, ?_⟩
  intro y hy
  exact hx.eq_of_period_eq f hg hy.1 (by rw [he]; exact hτ) (hy.2.trans he.symm)

end ComplexGeometry
