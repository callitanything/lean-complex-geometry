module

public import ComplexGeometryHRR.CotangentGoodBanach
public import ComplexGeometry.Sheaf.Comparison.ANNS.Canonical.Determinant

@[expose] public section

/-! The derivative of the transferred chart change is the conjugate of
the original tangent coordinate change. -/
noncomputable section
namespace IndexInterop
open ComplexGeometry ComplexGeometry.ANNSComparison ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.ComplexTangent
open TopologicalSpace IsManifold
open scoped ContDiff Manifold
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Read an ANNS tangent coordinate change in the original model. -/
theorem transferred_velocity (p q x : X) (hp : x ∈ (chartAt E p).source)
    (hq : x ∈ (chartAt E q).source) (v : H n) :
    (pure E X e).velocity p q x v =
      e (tangentCoordChange 𝓘(ℂ, E) p q x (e.symm v)) := by
  let g := chartAt E q ∘ (chartAt E p).symm
  let y := chartAt E p x
  have hd : DifferentiableAt ℂ g y := (analyticAt_change_chart hp hq).differentiableAt
  have h0 : HasFDerivAt g (fderiv ℂ g y) (e.symm (e y)) := by
    rw [e.symm_apply_apply]
    exact hd.hasFDerivAt
  have hy := h0.comp (e y) e.symm.hasFDerivAt
  have hh := e.hasFDerivAt.comp (e y) hy
  change fderiv ℂ (e ∘ (chartAt E q ∘ (chartAt E p).symm) ∘ e.symm)
    (e (chartAt E p x)) v = _
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_def, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  rfl

end IndexInterop
