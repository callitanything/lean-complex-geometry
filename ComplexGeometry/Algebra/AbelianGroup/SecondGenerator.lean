module

public import ComplexGeometry.Algebra.AbelianGroup.IntegerBasisPair
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Group.Int.Units

/-!
# Changes of a second generator fixing the first
-/

public section

open Function

namespace ComplexGeometry

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
  {g d d' z : G}

theorem IsIntegerBasisPair.add_left_multiple (h : IsIntegerBasisPair g d) (k : ℤ) :
    IsIntegerBasisPair g (k • g + d) := by
  constructor
  · intro x y hxy
    have he : (x.1 + x.2 * k) • g + x.2 • d =
        (y.1 + y.2 * k) • g + y.2 • d := by
      simpa only [smul_add, smul_smul, add_zsmul, add_assoc] using hxy
    obtain ⟨ha, hb⟩ := h.eq_coords he
    apply Prod.ext ?_ hb
    rw [hb] at ha
    exact add_right_cancel ha
  · intro x
    obtain ⟨a, b, he⟩ := h.exists_coords x
    refine ⟨(a - b * k, b), ?_⟩
    have hc : a - b * k + b * k = a := by ring
    simpa only [smul_add, smul_smul, ← add_zsmul, ← add_assoc, hc] using he

theorem IsIntegerBasisPair.change_second (h : IsIntegerBasisPair g d)
    (h' : IsIntegerBasisPair g d') :
    ∃ k : ℤ, d' = k • g + d ∨ d' = k • g - d := by
  obtain ⟨a, b, hab⟩ := h.exists_coords d'
  obtain ⟨c, k, hck⟩ := h'.exists_coords d
  have he : (c + k * a) • g + (k * b) • d = (0 : ℤ) • g + (1 : ℤ) • d := by
    calc
      _ = c • g + k • (a • g + b • d) := by
        simp only [smul_add, smul_smul, add_zsmul, add_assoc]
      _ = d := by rw [hab, hck]
      _ = _ := by simp
  have hb : k * b = 1 := (h.eq_coords he).2
  have hb' : b = 1 ∨ b = -1 := Int.eq_one_or_neg_one_of_mul_eq_one (by simpa [mul_comm] using hb)
  refine ⟨a, ?_⟩
  rcases hb' with hb' | hb'
  · left
    simpa [hb'] using hab.symm
  · right
    simpa [hb', sub_eq_add_neg] using hab.symm

end ComplexGeometry
