module

public import ComplexGeometry.Topology.Winding.Circle
public import Mathlib.Analysis.Complex.Circle

/-!
# Winding of a loop with a real angle lift

The angular increment is measured in turns. The loop with angle two pi
times the interval parameter evaluates to one in integral homology.
-/

public section

open CategoryTheory ANNS ANNS.AlgebraicTopology
open ANNS.Integral.ChainCohomology ANNS.Integral.SimplicialCochains
open scoped Simplicial Classical

namespace ComplexGeometry.Singular.Winding

open unitInterval
open ANNS.LineClass

private theorem turn_of_angle (a : I → ℝ) (ha : Continuous a) (n : ℤ)
    (hloop : Complex.exp ((a 1 : ℂ) * Complex.I) =
      Complex.exp ((a 0 : ℂ) * Complex.I))
    (hn : a 1 - a 0 = n * (2 * Real.pi)) :
    turn (fun t ↦ Complex.exp ((a t : ℂ) * Complex.I)) = n := by
  let L : I → ℂ := fun t ↦ ((a t : ℂ) * Complex.I) / period
  have hL : Continuous L := ((Complex.continuous_ofReal.comp ha).mul continuous_const).div_const _
  have hExp (t : I) : (Exp (L t)).val = Complex.exp ((a t : ℂ) * Complex.I) := by
    change Complex.exp (((a t : ℂ) * Complex.I) / period * period) = _
    rw [div_mul_cancel₀ _ period_ne]
  apply (Int.cast_injective : Function.Injective (fun k : ℤ ↦ (k : ℂ)))
  rw [cast_turn hL hExp, hloop]
  have hc : ((a 1 : ℂ) - (a 0 : ℂ)) = (n : ℂ) * (2 * Real.pi) := by
    exact_mod_cast hn
  have he : ((a 1 : ℂ) - (a 0 : ℂ)) * Complex.I = (n : ℂ) * period := by
    rw [hc]
    simp only [period]
    ring
  calc
    _ = (((a 1 : ℂ) - (a 0 : ℂ)) * Complex.I) / period := by simp only [L]; ring
    _ = ((n : ℂ) * period) / period := by rw [he]
    _ = (n : ℂ) := mul_div_cancel_right₀ _ period_ne

theorem circlePeriods_hurewicz_of_lift {x : Circle} (p : Path x x)
    (θ : I → ℝ) (hθ : Continuous θ) (hp : ∀ t, p t = Circle.exp (θ t))
    (n : ℤ) (hn : θ 1 - θ 0 = n * (2 * Real.pi)) :
    circlePeriods (hurewicz x (.of (.mk p))).toAdd = n := by
  let f : C(Circle, ℂ) := ContinuousMap.subtypeVal _
  let hf : ∀ x, f x ≠ 0 := by
    intro x
    have hx : ‖x.val‖ = 1 := by simp
    exact norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)
  change periods f hf (hurewicz x (.of (.mk p))).toAdd = n
  rw [periods_hurewicz]
  have hp' : f ∘ p = fun t ↦ Complex.exp ((θ t : ℂ) * Complex.I) := by
    funext t
    exact congrArg Subtype.val (hp t)
  rw [hp']
  apply turn_of_angle θ hθ n _ hn
  calc
    Complex.exp ((θ 1 : ℂ) * Complex.I) = (p 1).val := (congrArg Subtype.val (hp 1)).symm
    _ = (p 0).val := by simp
    _ = Complex.exp ((θ 0 : ℂ) * Complex.I) := congrArg Subtype.val (hp 0)

theorem circlePeriods_expLoop (p : Path (1 : Circle) 1)
    (hp : ∀ t, p t = Circle.exp (2 * Real.pi * t)) :
    circlePeriods (hurewicz 1 (.of (.mk p))).toAdd = 1 := by
  apply circlePeriods_hurewicz_of_lift p (fun t : I ↦ 2 * Real.pi * t)
    (continuous_const.mul continuous_subtypeVal) hp 1
  simp

theorem turn_expLoop :
    turn (fun t : I ↦ (Circle.exp (2 * Real.pi * t) : ℂ)) = 1 := by
  have hloop : Complex.exp (((2 * Real.pi * (1 : I) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * (0 : I) : ℝ) : ℂ) * Complex.I) := by
    simp [Complex.exp_two_pi_mul_I]
  have h := turn_of_angle (fun t : I ↦ 2 * Real.pi * t)
    (continuous_const.mul continuous_subtypeVal) 1 hloop (by simp)
  simpa only [Circle.coe_exp] using h

end ComplexGeometry.Singular.Winding
