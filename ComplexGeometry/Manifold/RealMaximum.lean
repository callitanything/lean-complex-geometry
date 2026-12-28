module

public import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Extrema of a real or imaginary part on a complex manifold
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry

theorem eq_of_real_part_max {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ∞ X] [PreconnectedSpace X] {f : X → ℂ}
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f) (x : X)
    (hx : ∀ z, (f z).re ≤ (f x).re) (y : X) : f x = f y := by
  let d : X → ℂ := fun z ↦ 1 - (f z - f x)
  have hdre (z : X) : 1 ≤ (d z).re := by simp [d]; linarith [hx z]
  have hd0 (z : X) : d z ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    have := hdre z
    simp [h] at this
    norm_num at this
  have hd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) d := by
    intro z
    exact mdifferentiableAt_const.sub ((hf z).sub mdifferentiableAt_const)
  let g : X → ℂ := fun z ↦ (d z)⁻¹
  have hg : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) g := fun z ↦ (hd z).inv (hd0 z)
  have hnorm (z : X) : 1 ≤ ‖d z‖ := by
    have h := Complex.abs_re_le_norm (d z)
    have h' := le_abs_self (d z).re
    linarith [hdre z]
  have hmax : IsMaxOn (norm ∘ g) Set.univ x := by
    intro z _
    change ‖(d z)⁻¹‖ ≤ ‖(d x)⁻¹‖
    have hdx : d x = 1 := by simp [d]
    simp only [hdx, norm_inv, norm_one, inv_one]
    exact (inv_le_one₀ (by linarith [hnorm z])).2 (hnorm z)
  have hgOn : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) g Set.univ :=
    fun z _ ↦ (hg z).mdifferentiableWithinAt
  have he := hgOn.eqOn_of_isPreconnected_of_isMaxOn_norm
    isPreconnected_univ isOpen_univ (Set.mem_univ x) hmax (Set.mem_univ y)
  change (d y)⁻¹ = (d x)⁻¹ at he
  have he' : d y = d x := inv_injective he
  change 1 - (f y - f x) = 1 - (f x - f x) at he'
  have : f y = f x := by linear_combination -he'
  exact this.symm

theorem eq_of_im_part_min {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ∞ X] [PreconnectedSpace X] {f : X → ℂ}
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f) (x : X)
    (hx : ∀ z, (f x).im ≤ (f z).im) (y : X) : f x = f y := by
  have hg : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun z ↦ Complex.I * f z) :=
    fun z ↦ mdifferentiableAt_const.mul (hf z)
  exact mul_left_cancel₀ Complex.I_ne_zero
    (eq_of_real_part_max hg x (fun z ↦ by simpa using hx z) y)

end ComplexGeometry
