module

public import ComplexGeometry.Surface.Intersection.Equation.ChartWedge
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.Manifold.Chart.ChartArea
import ComplexGeometry.Manifold.Product.ProductDifferential
import ComplexGeometry.Fibration.RegularFiber.FiberDifferential

/-!
# The chain rule for the two-function Jacobian in fixed charts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {k : Basis (Fin 2) ℂ E} {x : M} {m : ℕ} {f : M → ℂ}
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {p : X → M} {a y : X}

theorem chartDifferential_scalar_comp
    (ha : y ∈ (chartAt E a).source) (hb : p y ∈ (chartAt E (p a)).source)
    (hp : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p y)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f (p y)) :
    chartDifferential E ℂ (f ∘ p) a y =
      (chartDifferential E ℂ f (p a) (p y)).comp (chartDifferential E E p a y) := by
  have he : chartDifferential E E p a y =
      (preferredToChart hb).toLinearMap.comp ((modelDifferential E E p y).comp
        (preferredToChart ha).symm.toLinearMap) := rfl
  apply LinearMap.ext
  intro v
  rw [chartDifferential_scalar ha,LinearMap.comp_apply,chartDifferential_scalar hb,he]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
  unfold modelDifferential
  rw [mfderiv_comp y (hf.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))]
  rfl

theorem chartWedge_comp (k : Basis (Fin 2) ℂ E) {g : M → ℂ}
    (ha : y ∈ (chartAt E a).source) (hb : p y ∈ (chartAt E (p a)).source)
    (hp : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p y)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f (p y)) (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g (p y)) :
    chartWedge k (f ∘ p) (g ∘ p) a y =
      LinearMap.det (chartDifferential E E p a y) * chartWedge k f g (p a) (p y) := by
  rw [chartWedge,chartDifferential_scalar_comp ha hb hp hf,
    chartDifferential_scalar_comp ha hb hp hg,planeWedge_comp]
  rfl

theorem det_chartDifferential_ne_zero (hp : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p a) :
    LinearMap.det (chartDifferential E E p a a) ≠ 0 := by
  rw [chartDifferential_at_center]
  have hb : Bijective (modelDifferential E E p a) :=
    (hp.mfderivToContinuousLinearEquiv (by simp)).bijective
  exact (LinearEquiv.ofBijective _ hb).isUnit_det'.ne_zero

end ComplexGeometry
