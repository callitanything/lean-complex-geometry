module

public import ComplexGeometry.Manifold.DifferentialForm.ComplexPrimitive.Global
public import ComplexGeometry.Manifold.DifferentialForm.ComplexPrimitive.Transitions
public import ComplexGeometry.Surface.Period.Potential.LocalPotential
public import ComplexGeometry.Surface.Period.Potential.RealDC
public import ComplexGeometry.Surface.Period.Trace.Criterion
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction

/-!
# The global complex Hessian and its sign at a maximum
-/

@[expose] public noncomputable section

open TopologicalSpace ComplexGeometry Complex Filter Function Set TauCeti ContinuousAlternatingMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry.SurfaceAnalysis.Potentials
namespace ComplexGeometry.SurfaceAnalysis.Primitive
set_option maxHeartbeats 1340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]
set_option Elab.async false
local notation "J" => 𝓘(ℝ,E)

variable [Subsingleton (holomorphicCohomology E M 1)]
variable {η : SmoothForm 𝓘(ℝ,E) M ℝ 1}

theorem global_ddbar (hi : ∀ x, Invariant (E:=E) (mextDeriv η.val x)) :
    ∃ f : M → ℝ, ContMDiff J 𝓘(ℝ) ∞ f ∧ mextDeriv η.val = (2 : ℝ) • ddbarForm E f := by
  obtain ⟨u,hu,he⟩ := exists_global hi
  obtain ⟨θ,hθ,hh⟩ := smooth_decomposition hu
  have heq : η.val = -θ.val := by
    funext x
    ext v
    have ht : v = ![v 0] := by funext i; fin_cases i; rfl
    rw [ht]
    change η.val x ![v 0] = -θ.val x ![v 0]
    rw [hθ,he,neg_neg]
  refine ⟨imCLM ∘ u,imCLM.contDiff.comp_contMDiff hu,?_⟩
  rw [heq,mextDeriv_neg,hh,neg_smul,neg_neg]

theorem nonpos_point [Nonempty M] [CompactSpace M]
    (hi : ∀ x, Invariant (E:=E) (mextDeriv η.val x)) :
    ∃ x, ∀ v : E, mextDeriv η.val x ![v, I • v] ≤ 0 := by
  obtain ⟨f,hf,he⟩ := global_ddbar hi
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuous.continuousOn
  have hm : IsLocalMax f x := hx.isLocalMax univ_mem
  have h2 := (hf x).of_le (m:=2) (by simp)
  refine ⟨x,fun v ↦ ?_⟩
  have h := re_manifoldLeviForm_apply_self_nonpos_of_isLocalMax h2 hm v
  rw [he]
  change 2 * (ddbarForm E f x ![v,I • v] : ℝ) ≤ 0
  rw [ddbarForm_apply_of_contMDiffAt h2,map_smul]
  simp only [smul_eq_mul, mul_im, I_im, I_re, zero_mul, one_mul, zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h)

end ComplexGeometry.SurfaceAnalysis.Primitive
