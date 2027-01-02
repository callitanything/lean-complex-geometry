module

public import ComplexGeometry.Surface.Intersection.Positive.Proportionality
public import ComplexGeometry.Surface.Intersection.Positive.RationalApproximation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The sign of a positive cup product
-/

@[expose] public noncomputable section

namespace ComplexGeometry.SurfaceAnalysis.Matched
variable {G W : Type*} [AddCommGroup G] [Module ℤ G] [AddCommGroup W] [Module ℝ W]
    {b : LinearMap.BilinForm ℤ G} {q : LinearMap.BilinForm ℝ W}
    (m : Matched b q) {e f : G} {A B : W}
    {I H : Type*} [Fintype I] [AddCommGroup H] [Module ℤ H]
    (d : LinearMap.BilinForm ℤ H)

set_option maxHeartbeats 820000

theorem positive_integral_self
    (he : m.holds e A) (hf : m.holds f B)
    (hee : b e e = -1) (hff : b f f = -1)
    (hef : b e f = 0) (hfe : b f e = 0)
    (hs : ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ q (s • A + t • B) (s • A + t • B) ≤ 0)
    (w : I → H) (x : I → G) (u : I → W) (c : I → ℝ)
    (hx : ∀ i, m.holds (x i) (u i))
    (hxe : ∀ i, b (x i) e = 0) (hex : ∀ i, b e (x i) = 0)
    (hp : ∀ i j, b (x i) (x j) = d (w i) (w j))
    (hj : 0 < q (∑ i, c i • u i) (∑ i, c i • u i)) :
    ∃ z : H, 0 < d z z := by
  have hn := neg_nonneg.mpr (m.exceptional_sign he hf hee hff hef hfe hs)
  have h (i j : I) : q (u i) (u j) = -q A A * (d (w i) (w j) : ℝ) := by
    rw [m.proportional he hee (hx i) (hx j) (hxe i) (hex j),hp]
  have hsum : q (∑ i, c i • u i) (∑ i, c i • u i) =
      -q A A * IntegerModule.realSquare d w c := by
    rw [map_sum q,LinearMap.sum_apply]
    simp only [IntegerModule.realSquare,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_smul, LinearMap.smul_apply,h,smul_eq_mul]
    ring
  rw [hsum] at hj
  exact IntegerModule.integral_positive_of_real d w (pos_of_mul_pos_right hj hn)

end ComplexGeometry.SurfaceAnalysis.Matched
