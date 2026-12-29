module

public import ComplexGeometry.Surface.Period.Potential.LocalComparison
public import TauCeti.Geometry.Manifold.Complex.DdbarForm.DC

/-!
# Pullback formula for the complex Hessian of a squared norm
-/

@[expose] public noncomputable section

open Complex Module Filter Function Set TopologicalSpace TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace ComplexGeometry.SurfaceAnalysis.Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "J" => 𝓘(ℝ,E)

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem ddbar_sqHalf {g : M → ℂ} {x : M} (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) 2 g x)
    (v w : E) :
    ddbarForm E (sqHalf g) x ![v,w] =
      ((star (mvfderiv 𝓘(ℂ,E) g x v)) * mvfderiv 𝓘(ℂ,E) g x w).im := by
  have hc := manifoldLeviForm_comp_apply (g := g) (u := fun z : ℂ ↦ ‖z‖^2)
    (contDiff_norm_sq ℂ).contDiffAt.contMDiffAt hg
  have he : sqHalf g = (2 : ℝ)⁻¹ • ((fun z : ℂ ↦ ‖z‖^2) ∘ g) := by
    ext y
    simp only [sqHalf, comp_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [he, ddbarForm_smul]
  change (2 : ℝ)⁻¹ * ddbarForm E ((fun z : ℂ ↦ ‖z‖^2) ∘ g) x ![v,w] = _
  rw [ddbarForm_apply_vecCons, hc, hc, ← ddbarForm_apply_vecCons, ddbarForm_norm_sq]
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply g x v,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply g x w,
    NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply]
  rw [RCLike.inner_apply, mul_comm _ ((starRingEnd ℂ) _), inv_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rfl

end ComplexGeometry.SurfaceAnalysis.Potentials
