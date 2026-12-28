module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Basic
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.Curve.Germ.CurvePole

/-!
# One-forms and the determinant cocycle of a curve

A field of covectors, before imposing any regularity, is determined by
its scalar coefficients in the preferred frames. The determinant in the
canonical cocycle is the derivative in the rule for changing coordinates.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

/-- Preferred local coordinates of a field of covectors. -/
def oneFormCoefficients (B : Type*) [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ∞ B] : OneForm B ≃ₗ[ℂ] (B → ℂ) := by
  refine { toFun := fun η x ↦ η.coeff (chartAt ℂ x) (chartAt ℂ x x)
           invFun := fun f x ↦ f x • mvfderiv 𝓘(ℂ) (chartAt ℂ x) x
           left_inv := ?_
           right_inv := ?_
           map_add' := ?_
           map_smul' := ?_ }
  · intro η ξ
    funext x
    simp [OneForm.coeff_add]
  · intro c η
    funext x
    simp [OneForm.coeff_const_smul]
  · intro η
    funext x
    exact (OneForm.coeff_eq_iff η (chart_mem_maximalAtlas x) (mem_chart_source ℂ x)).mp rfl
  · intro f
    funext x
    exact (OneForm.coeff_eq_iff _ (chart_mem_maximalAtlas x) (mem_chart_source ℂ x)).mpr rfl

theorem oneFormCoefficients_apply (η : OneForm B) (x : B) :
    oneFormCoefficients B η x = η.coeff (chartAt ℂ x) (chartAt ℂ x x) := by
  rfl

theorem transition_curve (a b x : B) :
    transition ℂ a b x =
      deriv (chartAt ℂ a ∘ (chartAt ℂ b).symm) (chartAt ℂ b x) := by
  unfold transition
  rw [tangentCoordChange_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe, id_comp]
  change LinearMap.det (fderiv ℂ (chartAt ℂ a ∘ (chartAt ℂ b).symm) (chartAt ℂ b x) : ℂ →ₗ[ℂ] ℂ) = _
  have hf : (fderiv ℂ (chartAt ℂ a ∘ (chartAt ℂ b).symm) (chartAt ℂ b x) : ℂ →ₗ[ℂ] ℂ) =
      deriv (chartAt ℂ a ∘ (chartAt ℂ b).symm) (chartAt ℂ b x) • LinearMap.id := by
    ext
    simp [fderiv_eq_smul_deriv, mul_comm]
  rw [hf, LinearMap.det_smul]
  simp

theorem canonicalLine_coeff_oneForm (η : OneForm B) (b : B) :
    (canonicalLine ℂ B).coeff (oneFormCoefficients B η) b ∘ (chartAt ℂ b).symm
      =ᶠ[𝓝 (chartAt ℂ b b)] η.coeff (chartAt ℂ b) := by
  filter_upwards [(chartAt ℂ b).open_target.mem_nhds
    ((chartAt ℂ b).map_source (mem_chart_source ℂ b))] with z hz
  let x := (chartAt ℂ b).symm z
  have hx : x ∈ (chartAt ℂ b).source := (chartAt ℂ b).map_target hz
  have he := η.coeff_eq_coeff_mul_deriv (chart_mem_maximalAtlas x) (chart_mem_maximalAtlas b)
    (mem_chart_source ℂ x) hx
  rw [(chartAt ℂ b).right_inv hz] at he
  change transition ℂ x b x * oneFormCoefficients B η x = η.coeff (chartAt ℂ b) z
  rw [transition_curve, oneFormCoefficients_apply, (chartAt ℂ b).right_inv hz]
  exact (mul_comm _ _).trans he.symm

theorem oneForm_mem_canonicalLine_iff (η : OneForm B) :
    oneFormCoefficients B η ∈ (canonicalLine ℂ B).sections ↔ ∀ b, η.HolomorphicAt b := by
  rw [LineCocycle.mem_sections_iff_at_index]
  apply forall_congr'
  intro b
  change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞
    ((canonicalLine ℂ B).coeff (oneFormCoefficients B η) b) b ↔ _
  rw [← analyticAt_symm_curveChart_iff b (mem_chart_source ℂ b),
    analyticAt_congr (canonicalLine_coeff_oneForm η b)]
  exact (OneForm.holomorphicAt_def η b).symm

theorem curveMeromorphicAt_oneForm_iff (η : OneForm B) (b : B) :
    CurveMeromorphicAt ((canonicalLine ℂ B).coeff (oneFormCoefficients B η) b) b ↔
      η.MeromorphicAt b := by
  rw [OneForm.meromorphicAt_def]
  change _root_.MeromorphicAt _ _ ↔ _root_.MeromorphicAt _ _
  exact _root_.MeromorphicAt.meromorphicAt_congr
    ((canonicalLine_coeff_oneForm η b).filter_mono nhdsWithin_le_nhds)

theorem curveMeromorphicOrderAt_oneForm (η : OneForm B) (b : B) :
    curveMeromorphicOrderAt ((canonicalLine ℂ B).coeff (oneFormCoefficients B η) b) b =
      η.order b := by
  rw [OneForm.order_def]
  change _root_.meromorphicOrderAt _ _ = _root_.meromorphicOrderAt _ _
  exact meromorphicOrderAt_congr
    ((canonicalLine_coeff_oneForm η b).filter_mono nhdsWithin_le_nhds)

end ComplexGeometry
