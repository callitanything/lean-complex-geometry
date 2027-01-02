module

import ComplexGeometry.Surface.LinePair.Coefficient.Wedge
public import ComplexGeometry.Surface.LinePair.Coefficient.ChartCoefficient
public import ComplexGeometry.Surface.LinePair.Equation.Parallel
import ComplexGeometry.Surface.LinePair.Coefficient.Basis
import ComplexGeometry.Surface.LinePair.Coefficient.LocalEquation
import ComplexGeometry.Surface.LinePair.Equation.Primitive
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.ReduceModChar
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions

/-!
# Holomorphicity of a chart coefficient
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
private theorem lam_complex (l : E →L[ℝ] ℂ)
    (hl : ∀ v, (l (Complex.I • v)).im = (l v).re) :
    ∃ c : E →L[ℂ] ℂ, c.restrictScalars ℝ = l := by
  have hI (v : E) : l (Complex.I • v) = Complex.I • l v := by
    apply Complex.ext
    · have h := hl (Complex.I • v)
      simp only [smul_smul,Complex.I_mul_I, neg_smul,one_smul,map_neg,Complex.neg_im] at h
      simpa using h.symm
    · simpa using hl v
  have hs (c : ℂ) (v : E) : l (c • v) = c • l v := by
    rw [← Complex.re_add_im c]
    simp only [add_smul,mul_smul,Complex.coe_smul,map_add,map_smul,hI]
  let a : E →L[ℂ] ℂ := {
    toFun := l
    map_add' := map_add l
    map_smul' := hs
    cont := l.continuous
  }
  exact ⟨a, rfl⟩

omit [FiniteDimensional ℂ E] in
theorem hol_of_cr {g : E → ℂ} {z : E} (hg : DifferentiableAt ℝ g z)
    (h : ∀ v, fderiv ℝ (imCLM ∘ g) z (I • v) = fderiv ℝ (reCLM ∘ g) z v) :
    DifferentiableAt ℂ g z := by
  refine (differentiableAt_iff_restrictScalars (𝕜' := ℂ) ℝ hg).mpr (lam_complex _ ?_)
  intro v
  have he := h v
  rw [fderiv_comp z imCLM.differentiableAt hg, fderiv_comp z reCLM.differentiableAt hg,
    imCLM.fderiv, reCLM.fderiv] at he
  exact he

variable [T2Space M]

theorem chartCoeff_hol (b : Basis (Fin 2) ℂ E)
    {A : A₂} (h : Flat A) {s : V₂} {γ : Fin 2 → L2}
    (ha : ∀ i, AntiForm (γ i)) (hd : ∀ i, dualDiff A γ i = 0)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ IsManifold.maximalAtlas CM ∞ M)
    {z : E} (hz : z ∈ c.target)
    (hs : ∀ᶠ y in 𝓝 (c.symm z), Parallel A s y) :
    DifferentiableAt ℂ (chartCoeff b s γ c.symm) z := by
  have hp := contMDiffAt_symm_of_mem_maximalAtlas hc hz
  apply hol_of_cr (chartCoeff_diff b s γ hp)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨u,ℓ,he,eu,ev⟩ := test_vectors b hv
  obtain ⟨t,ht⟩ := local_test c hc hz ℓ
  have h₀ : mextDerivₗ D 3 (testThree A s γ t) = 0 :=
    frame_closed (by rw [finrank_eq_card_basis b];simp) h ha hd (fun i ↦ s i * t)
  have hh : ∀ᶠ y in 𝓝 z,
      let θ := cov c.symm (testThree A s γ t) y
      let g := chartCoeff b s γ c.symm y
      θ ![I • u,v,I • v] = 0 ∧ θ ![u,v,I • v] = 0 ∧
      θ ![u,I • u,I • v] = -g.re ∧ θ ![u,I • u,v] = -g.im := by
    filter_upwards [ht, (c.continuousAt_symm hz).eventually hs, c.open_target.mem_nhds hz]
      with y hy sy hz'
    exact test_three_values b ha (contMDiffAt_symm_of_mem_maximalAtlas hc hz') sy he eu ev hy
  exact closed_CR (u:=u) h₀ hp (hh.mono fun _ h ↦ h.1) (hh.mono fun _ h ↦ h.2.1)
    (hh.mono fun _ h ↦ h.2.2.1) (hh.mono fun _ h ↦ h.2.2.2)

end ComplexGeometry.SurfaceAnalysis.Twist
