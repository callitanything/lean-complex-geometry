module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Proportionality and signs for exceptional vectors
-/

@[expose] public noncomputable section

open Module
namespace ComplexGeometry.SurfaceAnalysis

variable {G W : Type*} [AddCommGroup G] [Module ℤ G] [AddCommGroup W] [Module ℝ W]

/-- Paired classes, closed under tensor products and integral tensor powers. -/
structure Matched (b : LinearMap.BilinForm ℤ G) (q : LinearMap.BilinForm ℝ W) where
  holds : G → W → Prop
  add : ∀ {x y u v}, holds x u → holds y v → holds (x+y) (u+v)
  mult : ∀ {x u}, holds x u → ∀ k : ℤ, holds (k • x) ((k : ℝ) • u)
  vanish : ∀ {x y u v}, holds x u → holds y v → b x y = 0 → q u v = 0

namespace Matched
variable {b : LinearMap.BilinForm ℤ G} {q : LinearMap.BilinForm ℝ W}
    (m : Matched b q)
    {e f x y : G} {A B u v : W}

set_option maxHeartbeats 650000

theorem proportional (he : m.holds e A) (hee : b e e = -1)
    (hx : m.holds x u) (hy : m.holds y v) (hxe : b x e = 0) (hey : b e y = 0) :
    q u v = -q A A * (b x y : ℝ) := by
  have h1 := m.vanish hx he hxe
  have h2 := m.vanish he hy hey
  have h : b (x + e) (y + b x y • e) = 0 := by
    simp [map_add,LinearMap.add_apply,hee,hxe,hey]
  have t := m.vanish (m.add hx he) (m.add hy (m.mult he (b x y))) h
  simp only [map_add,LinearMap.add_apply,map_smul,h1,h2,smul_eq_mul] at t
  linarith

theorem exceptional_sign (he : m.holds e A) (hf : m.holds f B)
    (hee : b e e = -1) (hff : b f f = -1)
    (hef : b e f = 0) (hfe : b f e = 0)
    (hs : ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ q (s • A + t • B) (s • A + t • B) ≤ 0) :
    q A A ≤ 0 := by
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
  exact nonpos_of_mul_nonpos_right (heq ▸ h) h4

end Matched
end ComplexGeometry.SurfaceAnalysis
