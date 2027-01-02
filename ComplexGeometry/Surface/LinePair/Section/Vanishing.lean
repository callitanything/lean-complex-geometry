module

import ComplexGeometry.Surface.LinePair.Section.Sections
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Morphism.Basic
public import ComplexGeometry.Surface.LinePair.Coefficient.ChartCoefficient
public import ComplexGeometry.Surface.LinePair.Section.Bundle
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Vanishing of sections and parallel solutions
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

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] in
theorem vanish_section {L : LineCocycle E M ι} {f : M → ℂ} (h : f ∈ L.sections)
    (hz : Subsingleton L.sections) (x : M) : f x = 0 :=
  congrFun (congrArg Subtype.val (hz.elim (⟨f,h⟩ : L.sections) 0)) x

omit [T2Space M] in
theorem vanish_parallel {A : A₂} {G : M → M₂} {L K : LineCocycle E M ι}
    (h₀ : RowFrames L G 0) (h₁ : RowFrames K G 1) (hG : ∀ x, LocalRows A (G x) x)
    (z₀ : Subsingleton L.sections) (z₁ : Subsingleton K.sections)
    {f : V₂} (hf : ∀ i, conn A f i = 0) : f = 0 := by
  funext i
  ext x
  have e₀ : dot₂ (G x 0) f x = 0 := vanish_section (section_parallel h₀ hG hf) z₀ x
  have e₁ : dot₂ (G x 1) f x = 0 := vanish_section (section_parallel h₁ hG hf) z₁ x
  have hg := (show ∀ᶠ y in 𝓝 x, isUnitDet (G x) y from
    (hG x).mono fun _ h ↦ h.1).self_of_nhds
  change f i x = 0
  rw [← repr_frame hg f i,frameVec,Fin.sum_univ_two]
  change _ * dot₂ (G x 0) f x + _ * dot₂ (G x 1) f x = 0
  rw [e₀,e₁,mul_zero,mul_zero,add_zero]

theorem vanish_dual (b : Basis (Fin 2) ℂ E)
    {A : A₂} {G : M → M₂} {L K : LineCocycle E M ι}
    (h₀ : RowFrames L G 0) (h₁ : RowFrames K G 1) (hG : ∀ x, LocalRows A (G x) x)
    (hA : Flat A)
    (z₀ : Subsingleton (L.homLine (canonicalLine E M)).sections)
    (z₁ : Subsingleton (K.homLine (canonicalLine E M)).sections)
    {γ : Fin 2 → L2} (ha : ∀ i, AntiForm (γ i)) (hd : ∀ i, dualDiff A γ i = 0) :
    γ = 0 := by
  funext i
  apply Subtype.ext
  funext x
  have e₀ : topCoeff b (cof (G x) 0) γ x = 0 :=
    vanish_section (section_dual b h₀ hG hA ha hd) z₀ x
  have e₁ : topCoeff b (cof (G x) 1) γ x = 0 :=
    vanish_section (section_dual b h₁ hG hA ha hd) z₁ x
  have hg := (show ∀ᶠ y in 𝓝 x, isUnitDet (G x) y from
    (hG x).mono fun _ h ↦ h.1).self_of_nhds
  have he : area (E:=E) ((γ i).val x) (b 0) (b 1) = 0 := by
    have hn (f : Zf) : (-f) x = -f x := rfl
    simp only [topCoeff,Fin.sum_univ_two,cof,Matrix.cons_val_zero,Matrix.cons_val_one,hn] at e₀ e₁
    unfold isUnitDet at hg
    fin_cases i <;> norm_num
    · linear_combination
        G x 0 0 x * e₀ + G x 1 0 x * e₁ -
          area (E:=E) ((γ 0).val x) (b 0) (b 1) * hg
    · linear_combination
        G x 0 1 x * e₀ + G x 1 1 x * e₁ -
          area (E:=E) ((γ 1).val x) (b 0) (b 1) * hg
  ext w
  rw [show w = ![w 0,w 1] by ext k;fin_cases k <;> rfl]
  have he' := area_det (E:=E) (ha i x) b (w 0) (w 1)
  rw [he,mul_zero] at he'
  exact congrArg Complex.re he'

end ComplexGeometry.SurfaceAnalysis.Twist
