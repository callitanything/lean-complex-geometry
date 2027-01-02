module

public import ComplexGeometry.Surface.Blowup.PointIncidence
import ComplexGeometry.Manifold.Canonical.Coordinates.OpenPower
public import Mathlib.LinearAlgebra.Basis.Fin
public import ComplexGeometry.Analysis.PuncturedSpace.Hopf

/-!
# The simple Jacobian factor in each blow-up chart
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace PointBlowup

/-- The first chart preserves the order of the coordinates. The second interchanges them. -/
def signedAxis (c : Bool) : (ℂ × ℂ) →L[ℂ] ℂ :=
  if c then -(ContinuousLinearMap.fst ℂ ℂ ℂ) else ContinuousLinearMap.fst ℂ ℂ ℂ

theorem signedAxis_eq_zero (c : Bool) (z : ℂ × ℂ) : signedAxis c z = 0 ↔ z.1 = 0 := by
  cases c <;> simp [signedAxis]

theorem surjective_signedAxis (c : Bool) : Surjective (signedAxis c) := by
  intro w
  cases c
  · exact ⟨(w, 0),rfl⟩
  · exact ⟨(-w,0),neg_neg w⟩

theorem jacobian_model (c : Bool) (z : ℂ × ℂ) :
    jacobian (model c) z = signedAxis c z := by
  have h₁ : HasFDerivAt (fun x : ℂ × ℂ ↦ x.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) z :=
    hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun x : ℂ × ℂ ↦ x.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) z :=
    hasFDerivAt_snd
  have h := h₁.mul h₂
  change LinearMap.det (fderiv ℂ (model c) z).toLinearMap = _
  cases c
  · rw [show fderiv ℂ (model false) z = _ from (h₁.prodMk h).fderiv]
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
      Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr, signedAxis]
  · rw [show fderiv ℂ (model true) z = _ from (h.prodMk h₁).fderiv]
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
      Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr, signedAxis]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (e : E ≃L[ℂ] ℂ × ℂ)

theorem jacobian_model_translate (c : Bool) (b x : E) :
    jacobian (fun v : E ↦ e.symm (model c (e v)) + b) x = signedAxis c (e x) := by
  let f := e.symm ∘ model c ∘ e
  have hf : DifferentiableAt ℂ f x := by
    exact (e.symm.differentiable.comp
      (((contDiff_model c).differentiable (by simp)).comp e.differentiable)) x
  have ht : jacobian (fun v ↦ f v + b) x = jacobian f x := by
    unfold jacobian
    rw [(hf.hasFDerivAt.add_const b).fderiv]
  have hj := jacobian_linear_conjugate e
    ((contDiff_model c).differentiable (by simp) (e x))
  rw [e.symm_apply_apply, jacobian_model] at hj
  exact ht.trans hj

end PointBlowup

end ComplexGeometry
