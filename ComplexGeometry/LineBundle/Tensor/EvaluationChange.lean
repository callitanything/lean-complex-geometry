module

public import ComplexGeometry.LineBundle.Tensor.Adjoint

/-!
# Changing the first factor in a tensor formula
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E M ι κ ν μ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ} {N : LineCocycle E M ν}
  {P : LineCocycle E M μ}

/-- A change of the first tensor factor precomposes the map obtained by
inserting a section of the second factor. -/
theorem Iso.toHomLine_tensor_trans_sections (u : P.Iso L) (φ : (L.tensor N).Iso K)
    (t : N.sections) :
    (((u.tensor (Iso.refl N)).trans φ).toHomLine.sectionsEquiv t) =
      (show L.Hom K from φ.toHomLine.sectionsEquiv t).comp u.hom := by
  apply Subtype.ext
  funext x
  rw [Iso.sectionsEquiv_apply,Iso.toHomLine_apply,Iso.trans_hom_apply]
  change φ.hom.val x * (u.hom.val x * 1) * t.val x =
    (φ.toHomLine.sectionsEquiv t).val x * u.hom.val x
  rw [Iso.sectionsEquiv_apply,Iso.toHomLine_apply,mul_one,mul_right_comm]

/-- Transport the distinguished section through a second presentation. -/
theorem Iso.sectionsEquiv_change (φ : N.Iso L) (ψ : N.Iso P) (t : N.sections) :
    (φ.symm.trans ψ).sectionsEquiv (φ.sectionsEquiv t) = ψ.sectionsEquiv t := by
  apply Subtype.ext
  funext x
  simp only [Iso.sectionsEquiv_apply,Iso.trans_hom_apply,Iso.symm_hom_apply]
  rw [mul_assoc,inv_mul_cancel_left₀ (φ.ne_zero x)]

end LineCocycle

end ComplexGeometry
