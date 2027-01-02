module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import ComplexGeometry.Manifold.DifferentialForm.ComplexPrimitive.Pullback
public import ComplexGeometry.Surface.LinePair.Equation.Alternative

/-!
# Evaluations of alternating forms on a complex basis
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

local notation "V₂" => Fin 2 → Zf
local notation "A₂" => Fin 2 → Fin 2 → L1
local notation "L3" => SmoothForm D M ℝ 3
local notation "L4" => SmoothForm D M ℝ 4

open ComplexGeometry ComplexGeometry.SurfaceAnalysis.Primitive
local notation "CM" => 𝓘(ℂ,E)

open ContinuousAlternatingMap

omit [FiniteDimensional ℂ E] in
theorem one_two_point (a : E [⋀^Fin 1]→L[ℝ] ℝ) (b : E [⋀^Fin 2]→L[ℝ] ℝ)
    (u v w : E) :
    a.wedge b ![u,v,w] = a ![u] * b ![v,w] -
    a ![v] * b ![u,w] + a ![w] * b ![u,v] := by
  let mul := ContinuousLinearMap.mul ℝ ℝ
  have he := curryLeftTopological_pairedWedge (k:=0) (l:=1) mul mul.continuous₂
    a b u ![v,w]
  rw [pairedWedge_apply_zero_left,pairedWedge_apply_one_one,curryLeftTopological_apply_apply,
    curryLeftTopological_apply_apply,curryLeftTopological_apply_apply,
    curryLeftTopological_apply_apply] at he
  rw [ContinuousAlternatingMap.wedge_def]
  refine he.trans ?_
  rw [show (0 : Fin 0 → E) = ![] by exact Subsingleton.elim _ _]
  change a ![u] * b ![v,w] + (-1:ℝ)^1 • (a ![v] * b ![u,w] - a ![w] * b ![u,v]) = _
  rw [smul_eq_mul]
  ring

omit [FiniteDimensional ℂ E] in
theorem one_two (a : L1) (γ : L2) (x : M) (u v w : E) :
    (SmoothForm.wedge a γ).val x ![u,v,w] = a.val x ![u] * γ.val x ![v,w] -
    a.val x ![v] * γ.val x ![u,w] + a.val x ![w] * γ.val x ![u,v] := by
  have he := one_two_point (E:=E) (a.val x) (γ.val x) u v w
  rw [ContinuousAlternatingMap.wedge_def] at he
  rw [coe_wedge,RoughForm.wedge_def,RoughForm.wedgeWith_apply']
  exact he

omit [FiniteDimensional ℂ E] in
theorem alt_four {a : E → E [⋀^Fin 3]→L[ℝ] ℝ} {x : E} (h : DifferentiableAt ℝ a x)
    (u v w z : E) :
    extDeriv a x ![u,v,w,z] = fderiv ℝ (fun y ↦ a y ![v,w,z]) x u -
     fderiv ℝ (fun y ↦ a y ![u,w,z]) x v + fderiv ℝ (fun y ↦ a y ![u,v,z]) x w -
     fderiv ℝ (fun y ↦ a y ![u,v,w]) x z := by
  have e0 : (0 : Fin 4).removeNth ![u,v,w,z] = ![v,w,z] := by ext i; fin_cases i <;> rfl
  have e1 : (1 : Fin 4).removeNth ![u,v,w,z] = ![u,w,z] := by ext i; fin_cases i <;> rfl
  have e2 : (2 : Fin 4).removeNth ![u,v,w,z] = ![u,v,z] := by ext i; fin_cases i <;> rfl
  have e3 : (3 : Fin 4).removeNth ![u,v,w,z] = ![u,v,w] := by ext i; fin_cases i <;> rfl
  rw [extDeriv_apply h,Fin.sum_univ_four,e0,e1,e2,e3]
  norm_num [smul_eq_mul]
  abel

end ComplexGeometry.SurfaceAnalysis.Twist
