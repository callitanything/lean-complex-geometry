module

public import ComplexGeometry.Surface.LinePair.Equation.Connection
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.Surface.LinePair.Coefficient.Holomorphicity

/-!
# Rows of the frame and dual columns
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

def cof (G : M₂) : M₂ := ![![G 1 1, -G 1 0], ![-G 0 1, G 0 0]]

def isUnitDet (G : M₂) (x : M) : Prop := G 0 0 x * G 1 1 x - G 0 1 x * G 1 0 x = 1

def dot₂ (s f : V₂) : Zf := ∑ i, s i * f i

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem dot₂_val (s f : V₂) (x : M) :
    dot₂ s f x = s 0 x * f 0 x + s 1 x * f 1 x := by
  rw [dot₂,Fin.sum_univ_two]; rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem dual_rows {G : M₂} {x : M} (h : isUnitDet G x) (i j : Fin 2) :
    dot₂ (G i) (cof G j) x = if i = j then 1 else 0 := by
  unfold isUnitDet at h
  rw [dot₂_val]
  fin_cases i <;> fin_cases j <;> norm_num [cof] <;> first | ring1 | linear_combination h

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem dual_cols {G : M₂} {x : M} (h : isUnitDet G x) (i j : Fin 2) :
    (∑ k, cof G k i * G k j : Zf) x = if i = j then 1 else 0 := by
  unfold isUnitDet at h
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [cof] <;> first | ring1 | linear_combination h

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem repr_frame {G : M₂} {x : M} (h : isUnitDet G x) (f : V₂) (i : Fin 2) :
    frameVec (cof G) (fun j ↦ dot₂ (G j) f) i x = f i x := by
  unfold isUnitDet at h
  rw [frameVec, Fin.sum_univ_two]
  change cof G 0 i x * dot₂ (G 0) f x + cof G 1 i x * dot₂ (G 1) f x = _
  rw [dot₂_val,dot₂_val]
  fin_cases i <;> norm_num [cof]
  · linear_combination f 0 x * h
  · linear_combination f 1 x * h

end ComplexGeometry.SurfaceAnalysis.Twist
