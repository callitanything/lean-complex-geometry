module

import ComplexGeometry.Analysis.Jacobian.TriangularJacobian
public import ComplexGeometry.Analysis.PuncturedSpace.Hopf

/-!
# The Jacobian in triangular coordinates
-/

public section

open Function

namespace ComplexGeometry

theorem jacobian_triangular_coordinates {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (e : E ≃L[ℂ] ℂ × ℂ)
    {f : E → E} {x : E} (hf : DifferentiableAt ℂ f x)
    {a b c : ℂ} {g : ℂ → ℂ}
    (he : ∀ z, e (f (e.symm z)) = (a * z.1 + b, c * z.2 + g z.1)) :
    jacobian f x = a * c := by
  let F : ℂ × ℂ → ℂ × ℂ := fun z ↦ e (f (e.symm z))
  have hf' : HasFDerivAt f (fderiv ℂ f x) (e.symm (e x)) := by
    simpa using hf.hasFDerivAt
  have hF : HasFDerivAt F
      (e.toContinuousLinearMap.comp ((fderiv ℂ f x).comp e.symm.toContinuousLinearMap)) (e x) := by
    exact e.toContinuousLinearMap.hasFDerivAt.comp _
      (hf'.comp _ e.symm.toContinuousLinearMap.hasFDerivAt)
  have hg : DifferentiableAt ℂ g (e x).1 := by
    have hh := ((hF.differentiableAt.snd).comp (e x).1
      (differentiableAt_id.prodMk (differentiableAt_const (e x).2))).sub_const (c * (e x).2)
    have heq : (fun t : ℂ ↦ (F (t, (e x).2)).2 - c * (e x).2) = g := by
      funext t
      change (e (f (e.symm (t, (e x).2)))).2 - c * (e x).2 = g t
      rw [he]
      simp
    exact heq ▸ hh
  have htriangle : jacobian F (e x) = a * c := by
    have heq : F = fun w : ℂ × ℂ ↦ (a * w.1 + b, c * w.2 + g w.1) := funext he
    rw [heq]
    exact jacobian_triangular a b c hg
  have hdet : jacobian F (e x) = jacobian f x := by
    unfold jacobian
    rw [hF.fderiv]
    change LinearMap.det ((e.toLinearEquiv : E →ₗ[ℂ] ℂ × ℂ) ∘ₗ
      (fderiv ℂ f x).toLinearMap ∘ₗ (e.toLinearEquiv.symm : ℂ × ℂ →ₗ[ℂ] E)) = _
    exact LinearMap.det_conj _ e.toLinearEquiv
  exact hdet.symm.trans htriangle

end ComplexGeometry
