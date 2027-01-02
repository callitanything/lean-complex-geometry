module

public import ComplexGeometry.Surface.LinePair.Equation.Parallel
import ComplexGeometry.Surface.LinePair.Equation.Wedge
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Closed forms in a parallel frame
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

theorem conn_primitive (d : finrank ℂ E = 2) {A : A₂} (h : Flat A)
    (f : V₂) {γ : Fin 2 → L2} (hγ : ∀ i, AntiForm (γ i)) :
    mextDerivₗ D 3 (∑ i, wedge (conn A f i) (γ i)) =
      -(∑ j, wedge (conn A f j) (dualDiff A γ j)) := by
  simp only [map_sum, d_outer, conn_cross d h _ _ (hγ _), dualDiff, map_sub,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun i j ↦ wedge (conn A f j) (wedge (A i j) (γ i)))]
  abel

theorem frame_closed (d : finrank ℂ E = 2) {A : A₂} (h : Flat A)
    {γ : Fin 2 → L2} (hγ : ∀ i, AntiForm (γ i))
    (hh : ∀ i, dualDiff A γ i = 0)
    (f : V₂) :
    mextDerivₗ D 3 (∑ i, wedge (conn A f i) (γ i)) = 0 := by
  rw [conn_primitive d h f hγ]
  simp [hh]

end ComplexGeometry.SurfaceAnalysis.Twist
