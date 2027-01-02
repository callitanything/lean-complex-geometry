module

public import ComplexGeometry.Surface.LinePair.Coefficient.Area
public import ComplexGeometry.Surface.LinePair.Equation.Connection
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import ComplexGeometry.Surface.LinePair.Coefficient.Evaluation
import ComplexGeometry.Surface.LinePair.Equation.FiniteSum
import ComplexGeometry.Surface.LinePair.Equation.Product
import ComplexGeometry.Surface.LinePair.Equation.Wedge
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Component identities for a parallel multiple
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

omit [FiniteDimensional ℂ E] in
theorem parallel_mul {A : A₂} {s : V₂} {x : M} (h : Parallel A s x)
    (a : Zf) (i : Fin 2) :
    (conn A (fun j ↦ s j * a) i).val x = (act (s i) (δ a)).val x := by
  have h₁ : conn A (fun j ↦ s j * a) i =
      act (s i) (δ a) + act a (conn A s i) := by
    simp only [conn,δ_mul,act_add_right,act_sum_right,add_assoc]
    congr 2
    apply Finset.sum_congr rfl
    intro k _
    rw [act_mul,act_comm]
  rw [h₁,Submodule.coe_add,Pi.add_apply,add_eq_left]
  have hz : (conn A s i).val x = (0:L1).val x := h i
  rw [act_congr (f:=a) rfl hz,act_zero_right]
  rfl

omit [FiniteDimensional ℂ E] in
theorem test_components (γ : L2) (a : L1) (s : Zf) (x : M) (h : AntiForm γ)
    (u v : E) (eu : a.val x ![u] = 1) (eiu : a.val x ![I • u] = 0)
    (ev : a.val x ![v] = 0) (eiv : a.val x ![I • v] = 0) :
    let θ := (SmoothForm.wedge (act s a) γ).val x
    let g := s x * area (E:=E) (γ.val x) u v
    θ ![I • u,v,I • v] = 0 ∧ θ ![u,v,I • v] = 0 ∧
    θ ![u,I • u,I • v] = -g.re ∧ θ ![u,I • u,v] = -g.im := by
  dsimp only
  have hγ : Anti (E:=E) (γ.val x) := h x
  have hneg (w : E) : a.val x ![-w] = -a.val x ![w] := one_neg a x w
  let b : E [⋀^Fin 2]→L[ℝ] ℝ := γ.val x
  change Anti b at hγ
  simp only [one_two,act_apply,I_smul_I_smul,hneg,eu,eiu,ev,eiv,area,mul_re,mul_im]
  have e (a c : E) : γ.val x ![a,c] = b ![a,c] := rfl
  simp only [e,hγ.diag,hγ u v,← hγ.mixed u v]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

end ComplexGeometry.SurfaceAnalysis.Twist
