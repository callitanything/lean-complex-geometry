module

public import ComplexGeometry.Surface.Intersection.Positive.Proportionality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Strictness in the exceptional directions
-/

@[expose] public noncomputable section

open Module
namespace ComplexGeometry.SurfaceAnalysis

variable {G W : Type*} [AddCommGroup G] [Module ℤ G] [AddCommGroup W] [Module ℝ W]

namespace Matched
variable {b : LinearMap.BilinForm ℤ G} {q : LinearMap.BilinForm ℝ W}
    (m : Matched b q)
    {e f x y : G} {A B u v : W}

set_option maxHeartbeats 650000

theorem exceptional_strict (he : m.holds e A) (hf : m.holds f B)
    (hee : b e e = -1) (hff : b f f = -1)
    (hef : b e f = 0) (hfe : b f e = 0)
    (hs : ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ q (s • A + t • B) (s • A + t • B) < 0) :
    q A A < 0 := by
  have h1 := m.vanish he hf hef
  have h2 := m.vanish hf he hfe
  have h3 := m.proportional he hee hf hf hfe hef
  rw [hff] at h3
  simp at h3
  obtain ⟨s,t,hst,h⟩ := hs
  have h4 : 0 < s^2 + t^2 := by
    rcases hst with hs|ht
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (sq_nonneg t)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_ne_zero ht)
  have heq : q (s • A + t • B) (s • A + t • B) = (s^2 + t^2) * q A A := by
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,h1,h2,h3,smul_eq_mul]
    ring
  exact neg_of_mul_neg_right (heq ▸ h) h4.le

end Matched
end ComplexGeometry.SurfaceAnalysis
