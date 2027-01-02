module

import ComplexGeometry.Surface.Period.Potential.SmoothExtension
public import ComplexGeometry.Surface.LinePair.Coefficient.CovariantDerivative
public import ComplexGeometry.Surface.LinePair.Equation.Projection
import ComplexGeometry.Manifold.DifferentialForm.ComplexPrimitive.Pullback
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.ReduceModChar

/-!
# The equation at a point in local coordinates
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
theorem test_deriv {p : E → M} {z : E} (hp : ContMDiffAt CM CM ∞ p z)
    {ℓ : E →L[ℂ] ℂ} {t : Zf}
    (e : (⇑t ∘ p) =ᶠ[𝓝 z] fun x ↦ ((ℓ x).re : ℂ)) (v : E) :
    (δ t).val (p z) ![tr p z v] = (ℓ v).re := by
  rw [δ_apply]
  have e₁ : tr p z v = (mfderiv D D p z v : E) := (mfderiv_real_apply hp v).symm
  rw [e₁,← defect_comp (t.contMDiff (p z)) hp]
  let a : E →L[ℝ] ℂ := ofRealCLM.comp (reCLM.comp (ℓ.restrictScalars ℝ))
  change ⇑t ∘ p =ᶠ[𝓝 z] ⇑a at e
  simp only [defect,mfderiv_eq_fderiv,e.fderiv_eq,a.fderiv]
  change -((a (I • v)).im - (a v).re) = (ℓ v).re
  simp [a]

theorem local_test [T2Space M] (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas CM ∞ M) {z : E} (hz : z ∈ c.target)
    (ℓ : E →L[ℂ] ℂ) :
    ∃ t : Zf, ∀ᶠ y in 𝓝 z, ∀ v : E,
      (δ t).val (c.symm y) ![tr c.symm y v] = (ℓ v).re := by
  let a : E →L[ℝ] ℂ := ofRealCLM.comp (reCLM.comp (ℓ.restrictScalars ℝ))
  have hh : ∀ᶠ x in 𝓝 (c.symm z), ContMDiffAt D 𝓘(ℝ,ℂ) ∞ (⇑a ∘ c) x := by
    filter_upwards [c.open_source.mem_nhds (c.map_target hz)] with x hx
    exact a.contDiff.comp_contMDiffAt (contMDiffAt_real
      (contMDiffAt_of_mem_maximalAtlas hc hx))
  obtain ⟨t,ht,he⟩ := extend_germ hh
  have ht' : t ∘ ⇑c.symm =ᶠ[𝓝 z] ⇑a := by
    filter_upwards [he.comp_tendsto (c.continuousAt_symm hz),c.open_target.mem_nhds hz]
      with y hy hy'
    exact hy.trans (congrArg a (c.right_inv hy'))
  refine ⟨⟨t,ht⟩,?_⟩
  filter_upwards [ht'.eventuallyEq_nhds,c.open_target.mem_nhds hz] with y hy hy'
  exact test_deriv (ℓ:=ℓ) (t:=⟨t,ht⟩) (contMDiffAt_symm_of_mem_maximalAtlas hc hy') hy

end ComplexGeometry.SurfaceAnalysis.Twist
