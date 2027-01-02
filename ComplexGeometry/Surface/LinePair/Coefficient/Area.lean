module

public import ComplexGeometry.Surface.LinePair.Equation.AntiInvariant
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.ReduceModChar
public import ComplexGeometry.Surface.LinePair.Coefficient.Evaluation

/-!
# The complex area and the determinant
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

def area (γ : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) : ℂ :=
  ⟨γ ![u,v],-γ ![I • u,v]⟩

variable (γ : E [⋀^Fin 2]→L[ℝ] ℝ)

omit [FiniteDimensional ℂ E] in
theorem area_add (u v w : E) :
    area γ (u+v) w = area γ u w + area γ v w := by
  apply Complex.ext
  · exact γ.toAlternatingMap.map_vecCons_add ![w] u v
  · change -γ ![I • (u+v),w] = -γ ![I • u,w] + -γ ![I • v,w]
    have ha : γ ![I • u + I • v,w] = γ ![I • u,w] + γ ![I • v,w] :=
      γ.toAlternatingMap.map_vecCons_add ![w] _ _
    rw [smul_add,ha,neg_add]

omit [FiniteDimensional ℂ E] in
theorem area_real (r : ℝ) (u v : E) :
    area γ (r • u) v = (r : ℂ) * area γ u v := by
  have he (z : E) : γ ![r • z,v] = r * γ ![z,v] :=
    γ.toAlternatingMap.map_vecCons_smul ![v] r z
  apply Complex.ext <;>
    simp only [area,Complex.mul_re,Complex.mul_im,ofReal_re,ofReal_im,zero_mul,
      sub_zero,add_zero,smul_comm I r, he, mul_neg,neg_zero]

omit [FiniteDimensional ℂ E] in
theorem area_I (u v : E) : area γ (I • u) v = I * area γ u v := by
  have he : γ ![-u,v] = -γ ![u,v] := by
    have h := γ.toAlternatingMap.map_vecCons_smul ![v] (-1:ℝ) u
    rw [neg_one_smul,neg_one_smul] at h
    exact h
  apply Complex.ext <;>
    simp only [area,I_mul_re,I_mul_im,smul_smul,I_mul_I,neg_one_smul,he,neg_neg]

omit [FiniteDimensional ℂ E] in
theorem area_smul (z : ℂ) (u v : E) :
    area γ (z • u) v = z * area γ u v := by
  rw [← z.re_add_im,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul,
      area_add,area_real,area_real,area_I]
  ring

variable {γ}

omit [FiniteDimensional ℂ E] in
theorem area_swap (h : Anti γ) (u v : E) : area γ v u = -area γ u v := by
  apply Complex.ext
  · exact γ.apply_vecCons_swap u v
  · change -γ ![I • v,u] = - -γ ![I • u,v]
    rw [h.mixed,apply_vecCons_swap]

omit [FiniteDimensional ℂ E] in
theorem area_det (h : Anti γ) (b : Basis (Fin 2) ℂ E) (u v : E) :
    area γ u v = b.det ![u,v] * area γ (b 0) (b 1) := by
  have dec (u v : E) : area γ u v =
      b.repr u 0 * area γ (b 0) v + b.repr u 1 * area γ (b 1) v := by
    have e := b.sum_repr u
    rw [Fin.sum_univ_two] at e
    rw [← area_smul,← area_smul, ← area_add, e]
  have zero (u : E) : area γ u u = 0 := by
    exact neg_eq_self.mp (area_swap h u u).symm
  rw [dec u,area_swap h v (b 0)]
  simp only [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [area_swap h v (b 1),dec v (b 0),dec v (b 1),zero,zero,area_swap h (b 0) (b 1)]
  ring

end ComplexGeometry.SurfaceAnalysis.Twist
