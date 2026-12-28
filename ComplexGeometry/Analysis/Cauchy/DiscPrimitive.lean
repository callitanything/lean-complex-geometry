module

public import ComplexGeometry.Analysis.Cauchy.HolomorphicIntegral
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The primitive on a disc normalized at its centre
-/

@[expose] public noncomputable section

open Filter Function Set Metric MeasureTheory
open scoped ContDiff Topology Interval

namespace ComplexGeometry

variable {D : Type*}
  {a : ℂ} {f : ℂ × D → ℂ} {U : Set D} {r : ℝ}

/-- A straight segment determines the additive constant simultaneously
for all parameters, even when their domain is disconnected. -/
def discPrimitive (a : ℂ) (f : ℂ × D → ℂ) (p : ℂ × D) : ℂ :=
  ∫ t : ℝ in 0..1, (p.1 - a) * f (a + t * (p.1 - a), p.2)

theorem mem_ball_on_complex_segment {z : ℂ} (hz : z ∈ ball a r) {t : ℝ}
    (ht : t ∈ [[(0 : ℝ),1]]) : a + t * (z - a) ∈ ball a r := by
  rw [uIcc_of_le zero_le_one] at ht
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) (mem_ball_iff_norm.mp hz)

@[simp] theorem discPrimitive_centre (a : ℂ) (f : ℂ × D → ℂ) (b : D) :
    discPrimitive a f (a,b) = 0 := by simp [discPrimitive]

theorem discPrimitive_eq_of_hasDerivAt {b : D} {g : ℂ → ℂ}
    (h : ∀ z ∈ ball a r, HasDerivAt g (f (z,b)) z)
    (hc : ContinuousOn (fun z ↦ f (z,b)) (ball a r))
    {z : ℂ} (hz : z ∈ ball a r) : discPrimitive a f (z,b) = g z - g a := by
  let l : ℝ → ℂ := fun t ↦ a + t * (z-a)
  have hl : MapsTo l [[(0 : ℝ),1]] (ball a r) :=
    fun _ ht ↦ mem_ball_on_complex_segment hz ht
  have hl' : Continuous l := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hder (t : ℝ) (ht : t ∈ [[(0 : ℝ),1]]) :
      HasDerivAt (g ∘ l) ((z-a) * f (l t,b)) t := by
    have he : HasDerivAt l (z-a) t := by
      simpa [l] using (((hasDerivAt_id' t).ofReal_comp.mul_const (z-a)).const_add a)
    exact (h _ (hl ht)).scomp t he
  have hint := (continuousOn_const (c := z-a) |>.mul (hc.comp hl'.continuousOn hl)).intervalIntegrable
    (μ := volume)
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint).trans ?_
  simp [l]

end ComplexGeometry
