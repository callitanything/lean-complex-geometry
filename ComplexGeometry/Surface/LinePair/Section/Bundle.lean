module

public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.Surface.LinePair.Section.Gluing
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
import ComplexGeometry.Surface.Period.Potential.SmoothExtension
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Constructing the line bundle from its rows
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

variable {ι : Type}

def RowFrames (L : LineCocycle E M ι) (G : M → M₂) (r : Fin 2) : Prop :=
  ∀ x, ∀ᶠ y in 𝓝 x, ∀ j,
    G x r j y = L.factor (L.indexAt y) (L.indexAt x) y * G y r j y ∧
    cof (G x) r j y = (L.factor (L.indexAt y) (L.indexAt x) y)⁻¹ * cof (G y) r j y

variable [T2Space M]

theorem row_scale {L : LineCocycle E M ι} {G : M → M₂} {r : Fin 2}
    (h : RowFrames L G r) (x : M) :
    ∀ᶠ y in 𝓝 x, ∃ f : Zf, ContMDiffAt CM 𝓘(ℂ) ∞ f y ∧
      (∀ j, ⇑(G x r j) =ᶠ[𝓝 y] ⇑(f * G y r j)) ∧
      ∀ j, cof (G x) r j y * f y = cof (G y) r j y := by
  filter_upwards [eventually_eventually_nhds.mpr (h x),
    (L.domain _).isOpen.mem_nhds (L.mem_domain x)] with y hx hy
  let a := L.factor (L.indexAt y) (L.indexAt x)
  have ha : ∀ᶠ z in 𝓝 y, ContMDiffAt CM 𝓘(ℂ) ∞ a z := by
    have ho := (L.domain (L.indexAt y)).isOpen.inter (L.domain (L.indexAt x)).isOpen
    filter_upwards [ho.mem_nhds (show y ∈ _ from ⟨L.mem_domain y,hy⟩)] with z hz
    exact (L.regular _ _ z hz).contMDiffAt (ho.mem_nhds hz)
  obtain ⟨f,hf,he⟩ := extend_germ (ha.mono fun _ hz ↦ contMDiffAt_real hz)
  refine ⟨⟨f,hf⟩,ha.self_of_nhds.congr_of_eventuallyEq he,?_,?_⟩
  · intro j
    filter_upwards [hx,h y,he,
      (L.domain _).isOpen.mem_nhds (L.mem_domain y),
      (L.domain (L.indexAt x)).isOpen.mem_nhds hy] with z h₀ h₁ h₂ hz hz'
    change G x r j z = f z * G y r j z
    rw [(h₀ j).1,(h₁ j).1,h₂,L.comp _ (L.indexAt y) _ z (L.mem_domain z) hz hz',mul_assoc]
  · intro j
    change cof (G x) r j y * f y = _
    have hn : a y ≠ 0 := L.factor_ne_zero (L.mem_domain y) hy
    rw [(hx.self_of_nhds j).2,he.eq_of_nhds]
    change ((a y)⁻¹ * _) * a y = _
    field_simp

theorem of_rowFrames {ι' : Type} {L : LineCocycle E M ι}
    {K : LineCocycle E M ι'} {G : M → M₂} (hd : ∀ x, ∀ᶠ y in 𝓝 x, isUnitDet (G x) y)
    (h₀ : RowFrames L G 0) (h₁ : RowFrames K G 1) :
    ∃ A : A₂, Flat A ∧ ∀ x, LocalRows A (G x) x := by
  obtain ⟨A,hA⟩ := glue_rows G hd (fun x ↦ by
    filter_upwards [row_scale h₀ x,row_scale h₁ x] with y hy hz i
    fin_cases i
    · exact hy
    · exact hz)
  exact ⟨A,fun x ↦ ⟨_,to_isFrame (hA x)⟩,hA⟩

end ComplexGeometry.SurfaceAnalysis.Twist
