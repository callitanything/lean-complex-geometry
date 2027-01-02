module

import ComplexGeometry.Surface.Intersection.Equation.WedgeSquare
public import ComplexGeometry.Surface.Intersection.Equation.ChartWedge
import ComplexGeometry.Manifold.Product.ProductDifferential
import ComplexGeometry.Manifold.Product.SumDifferential

/-!
# The second derivative along the common tangent
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {f g : M → ℂ}
variable [IsManifold 𝓘(ℂ,E) ∞ M] (k : Basis (Fin 2) ℂ E)
variable [FiniteDimensional ℂ E] {r a b : M → ℂ}
variable (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
    (hr : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ r x)
    (ha : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a x)
    (hb : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ b x)
    (he : r * r =ᶠ[𝓝 x] a * f + b * g)

include hf hg hr ha hb he

theorem chartWedge_eq_zero_of_square (hf0 : f x = 0) (hg0 : g x = 0)
    (hr0 : r x = 0) (hz : chartWedge k f g x x = 0)
    {v : E} (hv : modelDifferential E ℂ f x v = 0) (hw : modelDifferential E ℂ g x v = 0)
    (hn : modelDifferential E ℂ r x v ≠ 0)
    (hd : modelDifferential E ℂ (chartWedge k f g x) x v = 0) :
    chartWedge k r g x x = 0 := by
  have hi := chartWedge_square_identity k hf hg hr ha hb he
  have hm : modelDifferential E ℂ ((r + r) * chartWedge k r g x) x v =
      modelDifferential E ℂ (a * chartWedge k f g x + f * chartWedge k a g x +
        g * chartWedge k b g x) x v :=
    DFunLike.congr_fun (hi.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))) v
  have h₁ := contMDiffAt_chartWedge k hf hg
  have h₂ := contMDiffAt_chartWedge k ha hg
  have h₃ := contMDiffAt_chartWedge k hb hg
  have h₄ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (r + r) x := hr.add hr
  have h₅ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (a * chartWedge k f g x + f * chartWedge k a g x) x :=
    (ha.mul h₁).add (hf.mul h₂)
  rw [modelDifferential_mul h₄ (contMDiffAt_chartWedge k hr hg),
    modelDifferential_add hr hr,modelDifferential_add h₅ (hg.mul h₃),
    modelDifferential_add (ha.mul h₁) (hf.mul h₂),modelDifferential_mul ha h₁,
    modelDifferential_mul hf h₂,modelDifferential_mul hg h₃] at hm
  simp only [Pi.add_apply,hf0,hg0,hr0,hz,hv,hw,hd,mul_zero,zero_mul,zero_add,
    ← two_mul] at hm
  exact (mul_eq_zero.mp hm).resolve_right (mul_ne_zero two_ne_zero hn)

end ComplexGeometry
