module

public import ComplexGeometry.Surface.LinePair.Equation.Projection
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# The product rule for the projected operator
-/

@[expose] public noncomputable section

open TauCeti Module Bundle Function Complex
open scoped Manifold ContDiff TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise
namespace ComplexGeometry.SurfaceAnalysis.Twist

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "D" => 𝓘(ℝ,E)
local notation "J₀" => SmoothAlmostComplexStructure.ofComplexManifold E M

open Filter Set ComplexGeometry.SurfaceAnalysis.Potentials SmoothForm
open scoped Topology
local notation "Zf" => C^∞⟮D, M; 𝓘(ℝ,ℂ), ℂ⟯
local notation "L1" => SmoothForm D M ℝ 1
local notation "L2" => SmoothForm D M ℝ 2
local notation "R" => SmoothAlmostComplexStructure.covectorComplexStructure J₀

omit [FiniteDimensional ℂ E] in
theorem vec_one {a b : L1}
    (h : ∀ x : M, ∀ v : E, a.val x ![v] = b.val x ![v]) : a = b := by
  apply Subtype.ext
  funext x
  ext v
  rw [show v = ![v 0] by ext j; fin_cases j; rfl]
  exact h x (v 0)

def drv (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] (f : M → ℂ) (x : M) : E →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℂ) f x

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem defect_formula (f : M → ℂ) (x : M) (v : E) :
    defect E f x v = (drv E f x (I • v)).im - (drv E f x v).re := rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem mul_derivative {f g : M → ℂ} {x : M}
    (hf : ContMDiffAt D 𝓘(ℝ,ℂ) ∞ f x) (hg : ContMDiffAt D 𝓘(ℝ,ℂ) ∞ g x)
    (v : E) : (drv E (f*g) x v) =
      f x * (drv E g x v) + g x * (drv E f x v) := by
  have hf' := hf.mdifferentiableAt (by simp)
  have hg' := hg.mdifferentiableAt (by simp)
  have h : HasMFDerivAt D 𝓘(ℝ,ℂ) (f*g) x (f x • drv E g x + g x • drv E f x) := by
    refine ⟨hf.continuousAt.mul hg.continuousAt, ?_⟩
    convert! hf'.hasMFDerivAt.2.mul hg'.hasMFDerivAt.2 using 1
    simp [drv]
    rfl
  have hm : drv E (f*g) x = f x • drv E g x + g x • drv E f x :=
    h.mfderiv
  rw [hm]
  rfl

omit [FiniteDimensional ℂ E] in
theorem δ_mul (f g : Zf) : δ (f*g) = act f (δ g) + act g (δ f) := by
  apply vec_one
  intro x v
  simp only [Submodule.coe_add,Pi.add_apply,add_apply]
  erw [δ_apply,act_apply,act_apply,δ_apply,δ_apply,δ_apply,δ_apply]
  simp only [defect_formula]
  rw [ContMDiffMap.coe_mul,mul_derivative (f.contMDiff x) (g.contMDiff x),
    mul_derivative (f.contMDiff x) (g.contMDiff x)]
  simp only [Complex.add_im, Complex.add_re,Complex.mul_re,Complex.mul_im,
    smul_smul,I_mul_I,neg_one_smul,map_neg,neg_im]
  ring

omit [FiniteDimensional ℂ E] in
theorem δ_add (f g : Zf) : δ (f+g) = δ f + δ g := by
  apply vec_one
  intro x v
  simp only [Submodule.coe_add,Pi.add_apply,add_apply]
  erw [δ_apply,δ_apply,δ_apply]
  unfold defect
  rw [ContMDiffMap.coe_add, mfderiv_add ((f.contMDiff x).mdifferentiableAt (by simp))
    ((g.contMDiff x).mdifferentiableAt (by simp))]
  change -(((drv E f x (I • v)) + (drv E g x (I • v))).im -
    ((drv E f x v) + (drv E g x v)).re) = _
  simp only [add_re,add_im]
  exact (show ∀ a b c d : ℝ, -((a+b)-(c+d)) = -(a-c) + -(b-d) by intros; ring) _ _ _ _

omit [FiniteDimensional ℂ E] in
theorem act_mul (f g : Zf) (a : L1) : act (f*g) a = act f (act g a) := by
  apply vec_one
  intro x v
  erw [act_apply, act_apply, act_apply,act_apply]
  change a.val x ![v] * (f x*g x).re - a.val x ![I • v] * (f x*g x).im = _
  simp only [Complex.mul_re,Complex.mul_im,smul_smul,I_mul_I,neg_one_smul]
  erw [one_neg]
  ring

end ComplexGeometry.SurfaceAnalysis.Twist
