module

public import ComplexGeometryHRR.CotangentTangentRead

@[expose] public section

/-! The pointwise comparison of the original covector and the actual dual
of the transferred holomorphic tangent fiber. -/
noncomputable section
namespace IndexInterop
open ComplexGeometry ComplexGeometry.ANNSComparison ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open ANNS.ChapterIII.ComplexTangent Bundle
open TopologicalSpace IsManifold
open scoped ContDiff Manifold Bundle
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

/-- Change only the finite-dimensional tangent model, retaining the covector. -/
def covectorModelEquiv : (E →L[ℂ] ℂ) ≃ₗ[ℂ] Module.Dual ℂ (H n) where
  toFun a := (a.comp e.symm.toContinuousLinearMap).toLinearMap
  invFun a := a.toContinuousLinearMap.comp e.toContinuousLinearMap
  left_inv a := by ext v; simp
  right_inv a := by ext v; simp
  map_add' a b := by ext v; rfl
  map_smul' z a := by ext v; rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- In a chart, the dual bundle reads exactly the original chart covector
composed with the inverse model equivalence. -/
theorem covector_express_chart (α : X → E →L[ℂ] ℂ) (p x : X)
    (hp : x ∈ (chartAt E p).source) :
    Dual.express (Tangent.bundle (pure E X e)).data p x (covectorModelEquiv E e (α x)) =
      (chartCovector α p x).comp e.symm.toContinuousLinearMap := by
  ext v
  rw [Dual.express_apply, preferred_tangent_write E X e p x hp v]
  change α x (e.symm (e (tangentCoordChange 𝓘(ℂ, E) p x x (e.symm v)))) = _
  rw [e.symm_apply_apply]
  rfl

end IndexInterop
