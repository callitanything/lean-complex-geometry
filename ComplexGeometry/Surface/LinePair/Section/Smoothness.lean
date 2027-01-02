module

public import ComplexGeometry.LineBundle.Section.Operations
public import ComplexGeometry.Surface.LinePair.Section.Bundle
import ComplexGeometry.Surface.Period.Potential.SmoothExtension
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Smoothness of the rows of a pair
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

def RawPair (L : LineCocycle E M ι) (p : Fin 2 → M → ℂ × ℂ) : Prop :=
  (∀ y, (p 0 y).1 * (p 1 y).2 - (p 0 y).2 * (p 1 y).1 = 1) ∧
    ∀ x j, ∀ᶠ y in 𝓝 x, ContMDiffAt D 𝓘(ℝ,ℂ × ℂ) ∞
      (fun z ↦ (L.coeff (fun w ↦ (p j w).1) (L.indexAt x) z,
        (L.power (-1)).coeff (fun w ↦ (p j w).2) (L.indexAt x) z)) y

variable [T2Space M]

theorem RawPair.extend {L : LineCocycle E M ι} {p : Fin 2 → M → ℂ × ℂ}
    (h : RawPair L p) :
    ∃ G : M → M₂, ∀ x, ∀ᶠ y in 𝓝 x, ∀ j,
      G x 0 j y = L.factor (L.indexAt y) (L.indexAt x) y * (p j y).1 ∧
      G x 1 j y = (L.factor (L.indexAt y) (L.indexAt x) y)⁻¹ * (p j y).2 := by
  have h₁ (x : M) (j : Fin 2) := extend_germ (h.2 x j)
  choose F hF eF using h₁
  let a (x : M) (j : Fin 2) : Zf :=
    ⟨fun y ↦ (F x j y).1,(ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.comp_contMDiff (hF x j)⟩
  let b (x : M) (j : Fin 2) : Zf :=
    ⟨fun y ↦ (F x j y).2,(ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.comp_contMDiff (hF x j)⟩
  refine ⟨fun x ↦ ![a x,b x],fun x ↦ ?_⟩
  apply eventually_all.mpr
  intro j
  filter_upwards [eF x j] with y hy
  constructor
  · exact congrArg Prod.fst hy
  · have hh := congrArg Prod.snd hy
    change (F x j y).2 = L.factor (L.indexAt y) (L.indexAt x) y ^ (-1:ℤ) * (p j y).2 at hh
    rw [zpow_neg_one] at hh
    exact hh

theorem RawPair.rows {L : LineCocycle E M ι} {p : Fin 2 → M → ℂ × ℂ}
    (h : RawPair L p) :
    ∃ G : M → M₂, (∀ x, ∀ᶠ y in 𝓝 x, isUnitDet (G x) y) ∧
      RowFrames L G 0 ∧ RowFrames (L.power (-1)) G 1 := by
  obtain ⟨G,hG⟩ := h.extend
  have e₀ (y : M) (j) : G y 0 j y = (p j y).1 := by
    rw [((hG y).self_of_nhds j).1,L.self _ y (L.mem_domain y),one_mul]
  have e₁ (y : M) (j) : G y 1 j y = (p j y).2 := by
    rw [((hG y).self_of_nhds j).2,L.self _ y (L.mem_domain y),inv_one,one_mul]
  refine ⟨G,fun x ↦ ?_,fun x ↦ ?_,fun x ↦ ?_⟩
  · filter_upwards [hG x,(L.domain _).isOpen.mem_nhds (L.mem_domain x)] with y hy he
    have hn := L.factor_ne_zero (L.mem_domain y) he
    unfold isUnitDet
    rw [(hy 0).1,(hy 0).2,(hy 1).1,(hy 1).2,← h.1 y]
    field_simp
  · filter_upwards [hG x] with y hy j
    refine ⟨by rw [e₀,(hy j).1],?_⟩
    have hn (f : Zf) : (-f) y = -f y := rfl
    fin_cases j <;> norm_num [cof,hn] <;>
      first | rw [(hy 0).2,e₁] | rw [(hy 1).2,e₁]
  · filter_upwards [hG x] with y hy j
    change G x 1 j y = L.factor (L.indexAt y) (L.indexAt x) y ^ (-1:ℤ) * G y 1 j y ∧
      cof (G x) 1 j y =
        (L.factor (L.indexAt y) (L.indexAt x) y ^ (-1:ℤ))⁻¹ * cof (G y) 1 j y
    rw [zpow_neg_one,inv_inv,e₁,(hy j).2]
    have hn (f : Zf) : (-f) y = -f y := rfl
    fin_cases j <;> norm_num [cof,hn] <;>
      first | rw [(hy 0).1,e₀] | rw [(hy 1).1,e₀]

end ComplexGeometry.SurfaceAnalysis.Twist
