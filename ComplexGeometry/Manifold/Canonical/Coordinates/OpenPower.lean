module

import ComplexGeometry.Manifold.Product.OpenProjection
import ComplexGeometry.Manifold.Canonical.Descent.StandardVolume
public import ComplexGeometry.Manifold.Canonical.Ring.PowerTransfer
import ComplexGeometry.Manifold.Canonical.Section.PowerDescent

/-!
# Coefficients of integer powers on open domains

The source model can differ from the model of the target. A linear
identification fixes the scalar coefficient without changing the
Jacobian of each transformation preserving the projection.
-/

public section

open Function Set
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]

theorem jacobian_linear_conjugate (j : E ≃L[ℂ] F) {g : F → F} {x : F}
    (h : DifferentiableAt ℂ g x) :
    jacobian (j.symm ∘ g ∘ j) (j.symm x) = jacobian g x := by
  have hg : HasFDerivAt g (fderiv ℂ g x) (j (j.symm x)) := by simpa using h.hasFDerivAt
  have hd := j.symm.toContinuousLinearMap.hasFDerivAt.comp (j.symm x)
    (hg.comp _ j.toContinuousLinearMap.hasFDerivAt)
  unfold jacobian
  rw [show fderiv ℂ (j.symm ∘ g ∘ j) (j.symm x) = _ from hd.fderiv]
  exact LinearMap.det_conj (fderiv ℂ g x).toLinearMap j.symm.toLinearEquiv

theorem powerPullback_invariant_at {π : E → Y} {A : E → E} {x : E}
    (hA : ContDiffAt ℂ ∞ A x)
    (hπ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π (A x))
    (he : π ∘ A =ᶠ[𝓝 x] π) (m : ℤ) (f : Y → ℂ) :
    jacobian A x ^ m * powerPullback E π m f (A x) = powerPullback E π m f x := by
  have hj := mapJacobian_comp (contMDiffAt_iff_contDiffAt.mpr hA) hπ
  have ht : π (A x) = π x := he.eq_of_nhds
  have hk : mapJacobian E (π ∘ A) x (π (A x)) x = mapJacobian E π x (π x) x := by
    rw [ht]
    change jacobian (chartAt E (π x) ∘ (π ∘ A)) x = jacobian (chartAt E (π x) ∘ π) x
    unfold jacobian
    rw [(he.fun_comp _).fderiv_eq]
  rw [hk, show mapJacobian E A x (A x) x = jacobian A x from rfl] at hj
  rw [powerPullback, powerPullback, hj, mul_zpow, ht]
  ring

variable [FiniteDimensional ℂ E]

theorem differentiableAt_powerPullback {S : Set E} (ho : IsOpen S) {π : E → Y}
    (hp : IsLocalDiffeomorphOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π S) {m : ℤ} (f : canonicalPower E Y m)
    {x : E} (hx : x ∈ S) : DifferentiableAt ℂ (powerPullback E π m f.val) x := by
  have he : powerCoeff E m (powerPullback E π m f.val) x = powerPullback E π m f.val := by
    ext y
    rw [powerCoeff, transition_model, one_zpow, one_mul]
  have hf := contMDiffOn_powerPullback ho hp f x
  rw [he] at hf
  exact ((hf.contMDiffAt (Filter.inter_mem
    ((chartAt E x).open_source.mem_nhds (mem_chart_source E x)) (ho.mem_nhds hx))).mdifferentiableAt
      (by simp)).differentiableAt

theorem exists_open_power_coeff {U : TopologicalSpace.Opens F} [Nonempty U] {p : U → Y}
    (hp : IsLocalDiffeomorph 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ p) (j : E ≃L[ℂ] F)
    {m : ℤ} (f : canonicalPower E Y m) :
    ∃ u : F → ℂ, (∀ x : U, DifferentiableAt ℂ u x.val) ∧
      (∀ x : U, u x.val = 0 ↔ f.val (p x) = 0) ∧
      ∀ (g : F → F) (hg : MapsTo g U U), ContDiff ℂ ∞ g →
        (∀ x : U, p ⟨g x.val, hg x.property⟩ = p x) →
          ∀ x : U, jacobian g x.val ^ m * u (g x.val) = u x.val := by
  obtain ⟨π, hπ, he⟩ := exists_open_projection hp j
  have ho := U.isOpen.preimage j.continuous
  have hm (x : U) : j.symm x.val ∈ j ⁻¹' (U : Set F) := by
    rw [mem_preimage, j.apply_symm_apply]
    exact x.property
  refine ⟨powerPullback E π m f.val ∘ j.symm, fun x ↦
    (differentiableAt_powerPullback ho hπ f (hm x)).comp x.val j.symm.differentiableAt,
    fun x ↦ ?_, fun g hg hd ha x ↦ ?_⟩
  · have hn := mapJacobian_ne_zero (hπ ⟨_, hm x⟩) (mem_chart_source E _)
      (mem_chart_source E _)
    rw [comp_apply, powerPullback, mul_eq_zero, or_iff_right (zpow_ne_zero _ hn), he]
  let A := j.symm ∘ g ∘ j
  have hA : ContDiff ℂ ∞ A := j.symm.contDiff.comp (hd.comp j.contDiff)
  have ha' (y : U) : A (j.symm y.val) = j.symm (g y.val) := by simp [A]
  have hcomp : π ∘ A =ᶠ[𝓝 (j.symm x.val)] π := by
    filter_upwards [ho.mem_nhds (hm x)] with z hz
    let y : U := ⟨j z, hz⟩
    have hb : j.symm y.val = z := j.symm_apply_apply z
    rw [← hb, comp_apply, ha' y, he y]
    exact (he ⟨_, hg y.property⟩).trans (ha y)
  have hx : A (j.symm x.val) ∈ j ⁻¹' (U : Set F) := by
    rw [ha']
    exact hm ⟨_, hg x.property⟩
  have ht := powerPullback_invariant_at hA.contDiffAt (hπ ⟨_, hx⟩).contMDiffAt hcomp m f.val
  rw [show jacobian A (j.symm x.val) = jacobian g x.val from
    jacobian_linear_conjugate j (hd.differentiable (by simp) _), ha'] at ht
  exact ht

end ComplexGeometry
