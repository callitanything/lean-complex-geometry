module

public import ComplexGeometry.Surface.LinePair.Section.Rows
import ComplexGeometry.Surface.LinePair.Equation.FiniteSum
import ComplexGeometry.Surface.LinePair.Equation.Product
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Basify

/-!
# The connection applied to a row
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

local notation "M₂" => Fin 2 → V₂

def rowA (G : M₂) : A₂ := fun i j ↦ ∑ k, act (cof G k i) (δ (G k j))

def formRow (u : V₂) (z : Fin 2 → L1) : L1 := ∑ i, act (u i) (z i)

omit [FiniteDimensional ℂ E] in
theorem act_kronecker {f : Zf} {x : M} {i j : Fin 2}
    (h : f x = if i = j then 1 else 0) (a : L1) :
    (act f a).val x = (if i = j then a else 0 : L1).val x := by
  split at h <;> rename_i he
  · rw [ite_eq_left he,act_congr (g:=1) h rfl,act_one]
  · rw [ite_eq_right he,act_congr (g:=0) h rfl,act_zero]

omit [FiniteDimensional ℂ E] in
theorem rowA_left {G : M₂} {x : M} (h : isUnitDet G x)
    (i j : Fin 2) :
    (formRow (G i) (fun k ↦ rowA G k j)).val x = (δ (G i j)).val x := by
  have e : formRow (G i) (fun k ↦ rowA G k j) =
      ∑ r, act (dot₂ (G i) (cof G r)) (δ (G r j)) := by
    simp only [formRow,rowA,act_sum_right,dot₂,act_sum,act_mul]
    rw [Finset.sum_comm]
  rw [e,form_sum]
  refine Eq.trans (Finset.sum_congr rfl fun r _ ↦
    act_kronecker (dual_rows h i r) (δ (G r j))) ?_
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro r _ hr
    rw [ite_eq_right (Ne.symm hr)]
    rfl
  · simp

omit [FiniteDimensional ℂ E] in
theorem rowA_right {G : M₂} {x : M} (h : isUnitDet G x)
    (a : Fin 2 → L1) (i : Fin 2) :
    (∑ r, act (cof G r i) (formRow (G r) a) : L1).val x = (a i).val x := by
  have e : (∑ r, act (cof G r i) (formRow (G r) a) : L1) =
      ∑ k, act (∑ r, cof G r i * G r k) (a k) := by
    simp only [formRow,act_sum_right,act_sum,act_mul]
    rw [Finset.sum_comm]
  rw [e,form_sum]
  refine Eq.trans (Finset.sum_congr rfl fun r _ ↦
    act_kronecker (dual_cols h i r) (a r)) ?_
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro r _ hr
    rw [ite_eq_right (Ne.symm hr)]
    rfl
  · simp

end ComplexGeometry.SurfaceAnalysis.Twist
