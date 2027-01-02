module

public import ComplexGeometry.Surface.Intersection.Equation.ChartWedge
import ComplexGeometry.Manifold.Germ.AnalyticChart
import ComplexGeometry.Manifold.Product.ProductDifferential
import ComplexGeometry.Manifold.Product.SumDifferential

/-!
# Differentiating the square relation in a fixed chart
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

theorem chartWedge_square_identity :
    (r + r) * chartWedge k r g x =ᶠ[𝓝 x]
      a * chartWedge k f g x + f * chartWedge k a g x + g * chartWedge k b g x := by
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x),
    he.eventuallyEq_nhds,eventually_contMDiffAt_scalar hf,eventually_contMDiffAt_scalar hg,
    eventually_contMDiffAt_scalar hr,eventually_contMDiffAt_scalar ha,
    eventually_contMDiffAt_scalar hb] with y hy he' hf' hg' hr' ha' hb'
  have hd (v : E) :
      (r y + r y) * modelDifferential E ℂ r y v =
        a y * modelDifferential E ℂ f y v + f y * modelDifferential E ℂ a y v +
        (b y * modelDifferential E ℂ g y v + g y * modelDifferential E ℂ b y v) := by
    have hm : modelDifferential E ℂ (r * r) y v =
        modelDifferential E ℂ (a * f + b * g) y v :=
      DFunLike.congr_fun (he'.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))) v
    rw [modelDifferential_mul hr' hr',modelDifferential_add (ha'.mul hf') (hb'.mul hg'),
      modelDifferential_mul ha' hf',modelDifferential_mul hb' hg'] at hm
    rw [add_mul]
    exact hm
  simp only [Pi.mul_apply,Pi.add_apply,chartWedge_eq _ _ _ hy,planeWedge]
  linear_combination
    transition E y x y * modelDifferential E ℂ g y (k 1) * hd (k 0) -
    transition E y x y * modelDifferential E ℂ g y (k 0) * hd (k 1)

end ComplexGeometry
