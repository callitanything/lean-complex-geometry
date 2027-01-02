module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import ComplexGeometry.Surface.Metric.SelfDual.Projection

/-!
# The self-dual and anti-invariant parts
-/

@[expose] public noncomputable section

open TauCeti Module Bundle Function Manifold
open scoped Manifold RealInnerProductSpace ContDiff
namespace ComplexGeometry.SurfaceAnalysis.Twist

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "D" => 𝓘(ℝ,E)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {o : Manifold.Orientation 𝓘(ℝ,E) M (Fin (2+2))}
  {J : SmoothAlmostComplexStructure 𝓘(ℝ,E) M}
  (hJ : J.IsCompatibleOrientation o)

local notation "ΩJ" => (J.kahlerTwoForm hJ.inner_apply_apply)

def phase : SmoothForm.selfDualForms o →ₗ[ℝ] SmoothForm D M ℝ 0 :=
  (Real.sqrt 2 / 2) • (SmoothForm.innerZeroForm o ΩJ).comp (SmoothForm.selfDualForms o).subtype

def residual : SmoothForm.selfDualForms o →ₗ[ℝ] SmoothForm D M ℝ 2 :=
  Real.sqrt 2 • (SmoothForm.selfDualForms o).subtype - (SmoothForm.wedge ΩJ).comp (phase hJ)

theorem residual_apply (b : SmoothForm.selfDualForms o) :
    residual hJ b = Real.sqrt 2 • b.val - SmoothForm.wedge ΩJ (phase hJ b) := rfl

theorem self_dual_pair (b : SmoothForm.selfDualForms o) (x : M) (u v : TangentSpace D x) :
    b.val.val x ![J x u,J x v] + b.val.val x ![u,v] =
      (SmoothForm.innerZeroForm o ΩJ b.val).val x 0 * (ΩJ).val x ![u,v] := by
  let _ := o.fact_finrank_tangentSpace x
  obtain ⟨e,he,h₀,h₂⟩ := hJ.exists_frame x
  have hi := SmoothForm.hodgeStar_alternatingFormEquiv_symm_of_mem_selfDualForms o b.property x
  have hh := AlmostComplexStructure.lieMap_lieMap_of_hodgeStar_eq_self h₀ h₂ _ he hi
  have hJx (u v : TangentSpace D x) :
      ⟪J.almostComplexStructureAt x u,J.almostComplexStructureAt x v⟫ = ⟪u,v⟫ :=
    by simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hJ.inner_apply_apply x u v
  have ht := AlmostComplexStructure.inner_lieMap_lieMap_ιMulti hJx
    ((alternatingFormEquiv (TangentSpace D x) 2).symm (b.val.val x)) u v
  rw [hh, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_alternatingFormEquiv_symm_ιMulti, inner_alternatingFormEquiv_symm_ιMulti,
    ← alternatingFormEquiv_apply] at ht
  rw [SmoothForm.innerZeroForm_apply,alternatingFormInner_apply,
    J.alternatingFormEquiv_symm_kahlerTwoForm,J.kahlerTwoForm_apply]
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at ht
  linarith only [ht]

theorem residual_anti (b : SmoothForm.selfDualForms o) (x : M) (u v : TangentSpace D x) :
    (residual hJ b).val x ![J x u,J x v] = -(residual hJ b).val x ![u,v] := by
  have he : (ΩJ).val x ![J x u,J x v] = (ΩJ).val x ![u,v] := by
    rw [J.kahlerTwoForm_apply_two,J.kahlerTwoForm_apply_two,hJ.inner_apply_apply]
  have h := self_dual_pair hJ b x u v
  rw [residual_apply]
  simp only [Submodule.coe_sub,Submodule.coe_smul,Pi.sub_apply,Pi.smul_apply,
    smul_apply,sub_apply,
    SmoothForm.wedge_apply_zero_right,smul_eq_mul,he]
  have hp : (phase hJ b).val x 0 =
      Real.sqrt 2 / 2 * (SmoothForm.innerZeroForm o ΩJ b.val).val x 0 := rfl
  rw [hp]
  linear_combination Real.sqrt 2 * h

end ComplexGeometry.SurfaceAnalysis.Twist
