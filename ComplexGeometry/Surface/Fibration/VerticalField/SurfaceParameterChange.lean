module

public import ComplexGeometry.Curve.Chart.CurveParameter
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import ComplexGeometry.Manifold.Chart.ChartDifferential
import ComplexGeometry.Manifold.Derivative.LocalInverse
import ComplexGeometry.Manifold.Product.ProductDifferential
import ComplexGeometry.Surface.Fibration.VerticalField.PowerDifferential

/-!
# Variation of a base parameter in the preferred tangent frames
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

theorem modelDifferential_curveParameter_at {b z : B} (hz : z ∈ (chartAt ℂ b).source)
    (v : ℂ) : modelDifferential ℂ ℂ (curveParameter b) z v = transition ℂ b z z * v := by
  have hc := (isLocalDiffeomorphAt_chartAt hz).contMDiffAt
  have hd := ((hc.mdifferentiableAt (by simp)).hasMFDerivAt.sub
    (hasMFDerivAt_const (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) (chartAt ℂ b b) z)).mfderiv
  change mfderiv 𝓘(ℂ) 𝓘(ℂ) ((chartAt ℂ b : B → ℂ) - fun _ ↦ chartAt ℂ b b) z v = _
  rw [hd]
  change (mfderiv 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ b) z v : ℂ) - 0 = _
  rw [sub_zero,mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℂ)) hz]
  rw [transition,LinearMap.det_ring]
  change preferredToChart hz v = preferredToChart hz 1 * v
  simpa [mul_comm] using (preferredToChart hz).map_smul v (1 : ℂ)

variable {p : X → B} {b : B} {x y : X}

theorem chartDifferential_curveParameter_comp (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
    (hy : y ∈ (chartAt E x).source) (hz : p y ∈ (chartAt ℂ b).source) :
    chartDifferential E ℂ (curveParameter b ∘ p) x y =
      transition ℂ b (p y) (p y) •
        (modelDifferential E ℂ p y).comp (preferredToChart hy).symm.toLinearMap := by
  have ht := (contMDiffOn_curveParameter b (p y) hz).contMDiffAt
    ((chartAt ℂ b).open_source.mem_nhds hz)
  have he := mfderiv_comp y (ht.mdifferentiableAt (by simp))
    (hp.contMDiffAt.mdifferentiableAt (by simp))
  ext w
  rw [chartDifferential_scalar hy]
  have hc : modelDifferential E ℂ (curveParameter b ∘ p) y ((preferredToChart hy).symm w) =
      modelDifferential ℂ ℂ (curveParameter b) (p y)
        (modelDifferential E ℂ p y ((preferredToChart hy).symm w)) :=
    DFunLike.congr_fun he _
  rw [hc,modelDifferential_curveParameter_at hz]
  rfl

end ComplexGeometry
