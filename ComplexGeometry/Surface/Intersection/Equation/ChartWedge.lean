module

public import ComplexGeometry.Algebra.AlternatingForm.PlaneWedge
import ComplexGeometry.Manifold.Chart.ChartArea
import ComplexGeometry.Manifold.Product.SumDifferential
import ComplexGeometry.Manifold.Germ.AnalyticChart
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Manifold.Product.ProductDifferential

/-!
# The two-function Jacobian in a fixed chart
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {f g : M → ℂ}
variable [IsManifold 𝓘(ℂ,E) ∞ M] (k : Basis (Fin 2) ℂ E)

/-- The coefficient of the exterior product of two differentials in
the chart centered at the first point. -/
def chartWedge (f g : M → ℂ) (x y : M) : ℂ :=
  planeWedge k (chartDifferential E ℂ f x y) (chartDifferential E ℂ g x y)

theorem chartWedge_self (f g : M → ℂ) (x : M) :
    chartWedge k f g x x =
      planeWedge k (modelDifferential E ℂ f x) (modelDifferential E ℂ g x) := by
  rw [chartWedge,chartDifferential_at_center,chartDifferential_at_center]

theorem contMDiffAt_chartWedge (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (chartWedge k f g x) x :=
  ((contMDiffAt_chartDifferential hf (k 0)).mul
    (contMDiffAt_chartDifferential hg (k 1))).sub
      ((contMDiffAt_chartDifferential hf (k 1)).mul
        (contMDiffAt_chartDifferential hg (k 0)))

theorem chartWedge_swap (f g : M → ℂ) (x : M) :
    chartWedge k g f x = -chartWedge k f g x :=
  funext fun _ ↦ planeWedge_swap _ _ _

theorem chartWedge_eq (f g : M → ℂ) {y : M} (hy : y ∈ (chartAt E x).source) :
    chartWedge k f g x y = transition E y x y *
      planeWedge k (modelDifferential E ℂ f y) (modelDifferential E ℂ g y) := by
  let T := (preferredToChart hy).symm.toLinearMap
  have he (p : M → ℂ) :
      chartDifferential E ℂ p x y = (modelDifferential E ℂ p y).comp T :=
    LinearMap.ext fun v ↦ chartDifferential_scalar (f := p) hy v
  rw [chartWedge,he f,he g,planeWedge_comp]
  rfl

theorem chartWedge_sub_const [FiniteDimensional ℂ E] (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x) (c b : ℂ) :
    chartWedge k (fun y ↦ f y - c) (fun y ↦ g y - b) x =ᶠ[𝓝 x] chartWedge k f g x := by
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x),
    eventually_contMDiffAt_scalar hf,eventually_contMDiffAt_scalar hg] with y hy hf' hg'
  rw [chartWedge_eq _ _ _ hy,chartWedge_eq _ f g hy,
    modelDifferential_sub_const hf',modelDifferential_sub_const hg']

end ComplexGeometry
