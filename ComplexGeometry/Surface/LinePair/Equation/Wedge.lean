module

import ComplexGeometry.Surface.LinePair.Equation.Product
import ComplexGeometry.Surface.LinePair.Equation.Scalars
public import ComplexGeometry.Surface.LinePair.Equation.AntiInvariant
public import ComplexGeometry.Surface.LinePair.Equation.Projection
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Exterior derivatives of projected forms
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

def zconst (z : ℂ) : Zf := ⟨fun _ ↦ z,contMDiff_const⟩

omit [FiniteDimensional ℂ E] in
theorem δ_const (z : ℂ) : δ (E:=E) (M:=M) (zconst z) = 0 := by
  apply vec_one
  intro x v
  rw [δ_apply]
  change -defect E (fun _ : M ↦ z) x v = 0
  rw [defect_zero (f:=fun _ ↦ z) contMDiffAt_const]
  simp

omit [FiniteDimensional ℂ E] in
theorem act_zero_right (f : Zf) : act f 0 = 0 := by
  simp [act]

omit [FiniteDimensional ℂ E] in
theorem δ_I (f : Zf) : δ (zconst I * f) = R (δ f) := by
  rw [δ_mul,δ_const,act_zero_right,add_zero]
  apply vec_one
  intro x v
  rw [act_apply,rot_apply]
  simp [zconst]

theorem δ_wedge (d : finrank ℂ E = 2) {γ : L2} (h : AntiForm γ) (f : Zf) :
    wedge (mextDerivₗ D 1 (δ f)) γ = 0 :=
  wedge_anti d (δ_invariant f) h

theorem d_act_δ (d : finrank ℂ E = 2) {γ : L2} (h : AntiForm γ)
    (f g : Zf) : wedge (mextDerivₗ D 1 (act f (δ g))) γ =
      wedge (wedge (δ f) (δ g)) γ := by
  have hzero := δ_wedge d h (zconst I * g)
  rw [δ_I] at hzero
  rw [act,map_add,dscale,dscale]
  conv_rhs => rw [δ,alphaR]
  simp only [map_add,LinearMap.add_apply,shift_left,hzero,δ_wedge d h,map_zero,
    LinearMap.zero_apply,zero_add]
  rw [rotate_cross d h]

omit [FiniteDimensional ℂ E] in
theorem d_outer (a : L1) (γ : L2) : mextDerivₗ D 3 (wedge a γ) =
    wedge (mextDerivₗ D 1 a) γ - wedge a (mextDerivₗ D 2 γ) := by
  rw [mextDerivₗ_wedge a γ]
  change wedge (mextDerivₗ D 1 a) γ + (-1:ℝ)^1 • wedge a (mextDerivₗ D 2 γ) = _
  have h (a : SmoothForm D M ℝ 4) : (-1:ℝ) • a = -a := neg_one_smul ℝ a
  rw [pow_one,h, sub_eq_add_neg]

end ComplexGeometry.SurfaceAnalysis.Twist
