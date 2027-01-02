module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import ComplexGeometry.Surface.LinePair.Coefficient.Area

/-!
# Vectors used to evaluate the residual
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

theorem test_vectors (b : Basis (Fin 2) ℂ E) {v : E} (hv : v ≠ 0) :
    ∃ (u : E) (ℓ : E →L[ℂ] ℂ), b.det ![u,v] = 1 ∧ ℓ u = 1 ∧ ℓ v = 0 := by
  let ℓ : E →L[ℂ] ℂ :=
    (b.repr v 1 • b.coord 0 - b.repr v 0 • b.coord 1).toContinuousLinearMap
  have h (u : E) : ℓ u = b.det ![u,v] := by
    simp [ℓ, Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply,mul_comm]
  have hz : ℓ v = 0 := by
    simp [ℓ,mul_comm]
  suffices ∃ u, ℓ u ≠ 0 by
    obtain ⟨u,hu⟩ := this
    refine ⟨(ℓ u)⁻¹ • u,ℓ,?_,?_,hz⟩
    · rw [← h,map_smul,smul_eq_mul,inv_mul_cancel₀ hu]
    · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hu]
  by_contra! hn
  have h₀ := hn (b 0)
  have h₁ := hn (b 1)
  simp [ℓ] at h₀ h₁
  apply hv
  rw [← b.sum_repr v,Fin.sum_univ_two,h₀,h₁]
  simp

end ComplexGeometry.SurfaceAnalysis.Twist
