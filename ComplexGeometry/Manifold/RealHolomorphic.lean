module

public import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# A real-valued holomorphic function on a connected manifold
-/

public section

open scoped Manifold ContDiff

namespace ComplexGeometry

theorem eq_of_real_holomorphic {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [PreconnectedSpace X]
    {f : X → ℂ} (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f)
    (hr : ∀ z, (f z).im = 0) (x y : X) : f x = f y := by
  let d : X → ℂ := fun z ↦ f z - f x + Complex.I
  have hd0 (z : X) : d z ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [d, hr] at hi
  have hd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) d := by
    intro z
    exact ((hf z).sub mdifferentiableAt_const).add mdifferentiableAt_const
  let g : X → ℂ := fun z ↦ (d z)⁻¹
  have hg : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) g := fun z ↦ (hd z).inv (hd0 z)
  have hnorm (z : X) : 1 ≤ ‖d z‖ := by
    have h := Complex.abs_im_le_norm (d z)
    simpa [d, hr] using h
  have hmax : IsMaxOn (norm ∘ g) Set.univ x := by
    intro z hz
    change ‖(d z)⁻¹‖ ≤ ‖(d x)⁻¹‖
    have hx : d x = Complex.I := by simp [d]
    simp only [hx, norm_inv, Complex.norm_I, inv_one]
    exact (inv_le_one₀ (by linarith [hnorm z])).2 (hnorm z)
  have hgOn : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) g Set.univ :=
    fun z _ ↦ (hg z).mdifferentiableWithinAt
  have he := hgOn.eqOn_of_isPreconnected_of_isMaxOn_norm
    isPreconnected_univ isOpen_univ (Set.mem_univ x) hmax (Set.mem_univ y)
  change (d y)⁻¹ = (d x)⁻¹ at he
  have he' : d y = d x := inv_injective he
  change f y - f x + Complex.I = f x - f x + Complex.I at he'
  have : f y = f x := by linear_combination he'
  exact this.symm

end ComplexGeometry
