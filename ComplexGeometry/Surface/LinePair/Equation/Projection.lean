module

import ComplexGeometry.Surface.Period.Potential.LocalDefect
public import ComplexGeometry.Surface.LinePair.Equation.Adjoint
public import ComplexGeometry.Surface.Period.Pointwise.Trace
public import ComplexGeometry.Surface.Period.Potential.CauchyRiemann
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import ComplexGeometry.Surface.Period.Potential.Linearity
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The real projection on a complex one-form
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

def real₀ (f : Zf) : SmoothForm D M ℝ 0 :=
  SmoothForm.ofFunction ⟨reCLM ∘ f, reCLM.contDiff.comp_contMDiff f.contMDiff⟩

def imag₀ (f : Zf) : SmoothForm D M ℝ 0 :=
  SmoothForm.ofFunction ⟨imCLM ∘ f, imCLM.contDiff.comp_contMDiff f.contMDiff⟩

def act (f : Zf) (a : L1) : L1 :=
  wedge a (real₀ f) + wedge (R a) (imag₀ f)

def δ (f : Zf) : L1 := alphaR J₀ (real₀ f) (imag₀ f)

omit [FiniteDimensional ℂ E] in
@[simp] theorem real₀_apply (f : Zf) (x : M) : (real₀ f).val x 0 = (f x).re := by
  rw [real₀,coe_ofFunction,RoughForm.ofFunction_apply]
  rfl

omit [FiniteDimensional ℂ E] in
@[simp] theorem imag₀_apply (f : Zf) (x : M) : (imag₀ f).val x 0 = (f x).im := by
  rw [imag₀,coe_ofFunction,RoughForm.ofFunction_apply]
  rfl

omit [FiniteDimensional ℂ E] in
theorem rot_apply (a : L1) (x : M) (v : E) : (R a).val x ![v] = - a.val x ![I • v] := by
  have h := SmoothAlmostComplexStructure.covectorComplexStructure_apply_vec J₀ a x v
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply] at h
  exact h

omit [FiniteDimensional ℂ E] in
theorem act_apply (f : Zf) (a : L1) (x : M) (v : E) :
    (act f a).val x ![v] = a.val x ![v] * (f x).re - a.val x ![I • v] * (f x).im := by
  unfold act
  change (wedge a (real₀ f)).val x ![v] + (wedge (R a) (imag₀ f)).val x ![v] = _
  erw [wedge_apply_zero_right,wedge_apply_zero_right,real₀_apply,imag₀_apply,rot_apply]
  ring

omit [FiniteDimensional ℂ E] in
theorem one_neg (a : L1) (x : M) (v : E) : a.val x ![-v] = -a.val x ![v] := by
  have h := (a.val x).toAlternatingMap.map_vecCons_smul ![] (-1 : ℝ) v
  rw [neg_one_smul,neg_one_smul] at h
  exact h

omit [FiniteDimensional ℂ E] in
theorem δ_apply (f : Zf) (x : M) (v : E) :
    (δ f).val x ![v] = -defect E f x v := by
  have hi := imCLM.contDiff.comp_contMDiff f.contMDiff
  have hr := reCLM.contDiff.comp_contMDiff f.contMDiff
  have hp : (f : M → ℂ) = pair (reCLM ∘ f) (imCLM ∘ f) := by
    funext y
    exact (Complex.eta (f y)).symm
  have H := (congrArg (fun g ↦ defect E g x v) hp).trans (defect_pair (hr x) (hi x) v)
  change defect E f x v = _ at H
  unfold δ alphaR
  change (mextDerivₗ D 0 (real₀ f)).val x ![v] + ((R (mextDerivₗ D 0 (imag₀ f))).val x ![v]) = _
  rw [H,neg_sub,rot_apply]
  unfold imag₀ real₀
  erw [mextDerivₗ_apply, mextDerivₗ_apply, coe_ofFunction,coe_ofFunction,
    mextDeriv_ofFunction_apply,mextDeriv_ofFunction_apply]
  rfl

omit [FiniteDimensional ℂ E] in
theorem δ_invariant (f : Zf) (x : M) :
    Invariant (E:=E) ((mextDerivₗ D 1 (δ f)).val x) := by
  obtain ⟨η,hη,he⟩ := smooth_decomposition f.contMDiff
  have h : δ f = -η := by
    apply Subtype.ext
    funext y
    ext v
    rw [show v = ![v 0] by ext j; fin_cases j; rfl]
    exact (δ_apply f y (v 0)).trans (congrArg Neg.neg (hη y (v 0)).symm)
  rw [h,map_neg]
  intro a b
  simp only [Submodule.coe_neg,Pi.neg_apply,neg_apply,mextDerivₗ_apply,he]
  simp only [Pi.smul_apply, smul_apply]
  erw [ddbarForm_apply_I_smul]
  rfl

end ComplexGeometry.SurfaceAnalysis.Twist
