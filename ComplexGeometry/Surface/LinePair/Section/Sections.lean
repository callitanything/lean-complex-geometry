module

public import ComplexGeometry.Surface.LinePair.Section.Bundle
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Morphism.Basic
public import ComplexGeometry.Surface.LinePair.Coefficient.ChartCoefficient
import ComplexGeometry.Surface.LinePair.Coefficient.Holomorphicity
import ComplexGeometry.Surface.LinePair.Coefficient.Transition
import ComplexGeometry.Surface.LinePair.Section.Parallelism
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Parallel coefficients and sections of the dual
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

variable {ι : Type} [T2Space M]

omit [T2Space M] in
theorem section_parallel {A : A₂} {G : M → M₂} {L : LineCocycle E M ι} {r : Fin 2}
    (h : RowFrames L G r) (hG : ∀ x, LocalRows A (G x) x)
    {f : V₂} (hf : ∀ i, conn A f i = 0) :
    (fun y ↦ dot₂ (G y r) f y) ∈ L.sections := by
  rw [L.mem_sections_iff_at_index]
  intro x
  have hh : ∀ᶠ y in 𝓝 x, MDifferentiableAt CM 𝓘(ℂ) (dot₂ (G x r) f) y := by
    filter_upwards [show ∀ᶠ y in 𝓝 x, _ from hG x] with y hy
    have hp : Parallel A f y := fun i ↦ by rw [hf i];rfl
    have hd := (parallel_iff hy.1 hy.2 f).mp hp r
    refine mdifferentiable_of_zero ((dot₂ (G x r) f).contMDiff y) ?_
    funext v
    have hv := δ_apply (G x r |> fun s ↦ dot₂ s f) y v
    rw [hd] at hv
    exact neg_eq_zero.mp hv.symm
  refine (hol_of_near hh).congr_of_eventuallyEq ?_
  filter_upwards [h x] with y hy
  change _ * dot₂ (G y r) f y = dot₂ (G x r) f y
  rw [dot₂_val,dot₂_val,(hy 0).1,(hy 1).1]
  ring

theorem section_dual (b : Basis (Fin 2) ℂ E)
    {A : A₂} {G : M → M₂} {L : LineCocycle E M ι} {r : Fin 2}
    (h : RowFrames L G r) (hG : ∀ x, LocalRows A (G x) x)
    (hA : Flat A) {γ : Fin 2 → L2} (ha : ∀ i, AntiForm (γ i))
    (hd : ∀ i, dualDiff A γ i = 0) :
    (fun y ↦ topCoeff b (cof (G y) r) γ y) ∈ (L.homLine (canonicalLine E M)).sections := by
  rw [LineCocycle.mem_sections_iff_at_index]
  intro x
  let c := chartAt E x
  have hc : c ∈ IsManifold.maximalAtlas CM ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hh : ∀ᶠ y in 𝓝 x, MDifferentiableAt CM 𝓘(ℂ)
      (chartCoeff b (cof (G x) r) γ c.symm ∘ c) y := by
    filter_upwards [c.open_source.mem_nhds (mem_chart_source E x),
      eventually_eventually_nhds.mpr (to_isFrame (hG x)).1] with y hy he
    have h₀ : ∀ᶠ z in 𝓝 (c.symm (c y)), Parallel A (cof (G x) r) z := by
      rw [c.left_inv hy]
      exact he.mono fun _ hz ↦ hz r
    exact (mdifferentiableAt_iff_differentiableAt.mpr
      (chartCoeff_hol b hA ha hd hc (c.map_source hy) h₀)).comp y
      ((contMDiffAt_of_mem_maximalAtlas hc hy).mdifferentiableAt (by simp))
  refine (hol_of_near hh).congr_of_eventuallyEq ?_
  filter_upwards [h x,c.open_source.mem_nhds (mem_chart_source E x)] with y hy hy'
  change (L.factor (L.indexAt y) (L.indexAt x) y ^ (-1:ℤ) * transition E y x y) *
    topCoeff b (cof (G y) r) γ y = chartCoeff b (cof (G x) r) γ c.symm (c y)
  rw [zpow_neg_one,chartCoeff_change b _ ha hy']
  unfold topCoeff
  simp only [Fin.sum_univ_two,(hy 0).2,(hy 1).2]
  ring

end ComplexGeometry.SurfaceAnalysis.Twist
