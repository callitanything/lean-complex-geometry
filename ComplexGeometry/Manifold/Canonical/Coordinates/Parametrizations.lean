module

import ComplexGeometry.Manifold.Canonical.Coordinates.OpenPower
public import ComplexGeometry.Manifold.Canonical.Ring.PowerTransfer
import ComplexGeometry.Manifold.Canonical.Section.PowerDescent

/-!
# Comparing scalar pluricanonical coefficients for two parametrizations
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

/-- The same linear identification is used for both parameter domains.
Its determinant cancels from the comparison on their overlap. -/
theorem powerPullback_change_at (j : E ≃L[ℂ] F) {p q : E → X} {A : F → F} {x : F}
    (hA : ContDiffAt ℂ ∞ A x)
    (hq : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ q (j.symm (A x)))
    (he : q ∘ j.symm ∘ A =ᶠ[𝓝 x] p ∘ j.symm) (m : ℤ) (f : X → ℂ) :
    jacobian A x ^ m * powerPullback E q m f (j.symm (A x)) =
      powerPullback E p m f (j.symm x) := by
  let B := j.symm ∘ A ∘ j
  have hB : ContDiffAt ℂ ∞ B (j.symm x) :=
    j.symm.contDiff.contDiffAt.comp _ ((show ContDiffAt ℂ ∞ A (j (j.symm x)) by
      rwa [j.apply_symm_apply]).comp _ j.contDiff.contDiffAt)
  have hx : B (j.symm x) = j.symm (A x) := by simp [B]
  have hloc : q ∘ B =ᶠ[𝓝 (j.symm x)] p := by
    have ht : Tendsto j (𝓝 (j.symm x)) (𝓝 x) := j.continuous.continuousAt.tendsto.trans
      (by rw [j.apply_symm_apply])
    filter_upwards [ht.eventually he] with y hy
    simpa only [B,comp_apply,j.symm_apply_apply] using hy
  have hd := mapJacobian_comp (contMDiffAt_iff_contDiffAt.mpr hB)
    (show ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ q (B (j.symm x)) by rwa [hx])
  have ht : q (B (j.symm x)) = p (j.symm x) := hloc.eq_of_nhds
  have hk : mapJacobian E (q ∘ B) (j.symm x) (q (B (j.symm x))) (j.symm x) =
      mapJacobian E p (j.symm x) (p (j.symm x)) (j.symm x) := by
    rw [ht]
    change jacobian (chartAt E (p (j.symm x)) ∘ (q ∘ B)) (j.symm x) =
      jacobian (chartAt E (p (j.symm x)) ∘ p) (j.symm x)
    unfold jacobian
    rw [(hloc.fun_comp _).fderiv_eq]
  rw [hk,show mapJacobian E B (j.symm x) (B (j.symm x)) (j.symm x) =
    jacobian A x from jacobian_linear_conjugate j (hA.differentiableAt (by simp))] at hd
  rw [← hx,powerPullback,powerPullback,hd,mul_zpow,ht]
  ring

end ComplexGeometry
