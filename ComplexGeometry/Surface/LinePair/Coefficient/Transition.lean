module

import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.Canonical.Section.Power
public import ComplexGeometry.Surface.LinePair.Coefficient.ChartCoefficient
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# The transition law for a holomorphic coefficient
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

omit [FiniteDimensional ℂ E] in
theorem chart_inverse_tr {x y : M} (hy : y ∈ (chartAt E x).source) :
    tr (chartAt E x).symm (chartAt E x y) = tangentCoordChange CM x y y := by
  let c := chartAt E x
  have hc : c ∈ IsManifold.maximalAtlas CM ∞ M := IsManifold.chart_mem_maximalAtlas x
  have h₁ := (contMDiffAt_of_mem_maximalAtlas hc hy).mdifferentiableAt (by simp)
  have h₂ := (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hy)).mdifferentiableAt (by simp)
  have hi : ⇑c.symm ∘ c =ᶠ[𝓝 y] id := by
    filter_upwards [c.open_source.mem_nhds hy] with z hz
    exact c.left_inv hz
  have hd := mfderiv_comp y h₂ h₁
  rw [hi.mfderiv_eq, mfderiv_id] at hd
  have he : (tr c.symm (c y)).toLinearMap.comp
      (tangentCoordChange CM y x y).toLinearMap = LinearMap.id := by
    ext v
    have ee := DFunLike.congr_fun hd (v : TangentSpace CM y)
    rw [mfderiv_chartAt_eq_tangentCoordChange (I:=CM) hy] at ee
    exact ee.symm
  ext v
  have eq := DFunLike.congr_fun he (tangentCoordChange CM x y y v)
  have eq' := DFunLike.congr_fun (tangentCoordChange_inverse hy) v
  change tr c.symm (c y) ((tangentCoordChange CM y x y) (tangentCoordChange CM x y y v)) =
    tangentCoordChange CM x y y v at eq
  change tangentCoordChange CM y x y (tangentCoordChange CM x y y v) = v at eq'
  rw [eq'] at eq
  exact eq

omit [FiniteDimensional ℂ E] in
theorem chartCoeff_change (b : Basis (Fin 2) ℂ E) (s : V₂)
    {γ : Fin 2 → L2} (ha : ∀ i, AntiForm (γ i))
    {x y : M} (hy : y ∈ (chartAt E x).source) :
    chartCoeff b s γ (chartAt E x).symm (chartAt E x y) =
      transition E y x y * topCoeff b s γ y := by
  have h : chartAt E x ∈ IsManifold.maximalAtlas CM ∞ M := IsManifold.chart_mem_maximalAtlas x
  rw [chartCoeff_det b s ha (contMDiffAt_symm_of_mem_maximalAtlas h
    ((chartAt E x).map_source hy)),chart_inverse_tr hy,(chartAt E x).left_inv hy]
  have he := b.det_comp (tangentCoordChange CM x y y).toLinearMap b
  rw [b.det_self,mul_one] at he
  exact congrArg (· * topCoeff b s γ y) he

theorem hol_of_near {g : M → ℂ} {x : M}
    (hh : ∀ᶠ y in 𝓝 x, MDifferentiableAt CM 𝓘(ℂ) g y) :
    ContMDiffAt CM 𝓘(ℂ) ∞ g x := by
  obtain ⟨U,hU,houp,hx⟩ := mem_nhds_iff.mp hh
  have hd : MDifferentiableOn CM 𝓘(ℂ) g U :=
    fun y hy ↦ (show MDifferentiableAt CM 𝓘(ℂ) g y from hU hy).mdifferentiableWithinAt
  exact (hd.contMDiffOn houp).contMDiffAt (houp.mem_nhds hx)

end ComplexGeometry.SurfaceAnalysis.Twist
