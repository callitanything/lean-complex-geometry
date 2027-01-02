module

import ComplexGeometry.Surface.LinePair.Section.Parallelism
public import ComplexGeometry.Surface.LinePair.Equation.Parallel
public import ComplexGeometry.Surface.LinePair.Section.Connection
import ComplexGeometry.Surface.LinePair.Equation.FiniteSum
import ComplexGeometry.Surface.LinePair.Equation.Product
import ComplexGeometry.Surface.LinePair.Equation.Wedge
import ComplexGeometry.Surface.Period.Potential.SmoothExtension
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Assembling rows on a change of frame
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

def LocalRows (A : A₂) (G : M₂) (x : M) : Prop :=
  ∀ᶠ y in 𝓝 x, isUnitDet G y ∧ ∀ i j, (A i j).val y = (rowA G i j).val y

omit [FiniteDimensional ℂ E] in
theorem to_isFrame {A : A₂} {G : M₂} {x : M} (h : LocalRows A G x) :
    IsFrame A (cof G) x := by
  constructor
  · filter_upwards [eventually_eventually_nhds.mpr h] with y hy j
    rw [parallel_iff hy.self_of_nhds.1 hy.self_of_nhds.2]
    intro r
    have e : (dot₂ (G r) (cof G j) : M → ℂ) =ᶠ[𝓝 y] zconst (E:=E) (M:=M)
        (if r = j then 1 else 0) := hy.mono fun _ he ↦ dual_rows he.1 r j
    rw [δ_congr e,δ_const]
    rfl
  · intro f
    refine ⟨fun j ↦ dot₂ (G j) f,fun i ↦ ?_⟩
    exact h.mono fun _ he ↦ (repr_frame he.1 f i).symm

omit [FiniteDimensional ℂ E] in
theorem hol_δ {r : Zf} {x : M} (hr : ContMDiffAt CM 𝓘(ℂ) ∞ r x) :
    (δ r).val x = 0 := by
  ext v
  rw [show v = ![v 0] by ext j; fin_cases j; rfl]
  erw [δ_apply,defect_zero hr]
  simp

omit [FiniteDimensional ℂ E] in
theorem act_transition {r f g a b : Zf} {x : M}
    (hr : ContMDiffAt CM 𝓘(ℂ) ∞ r x)
    (he : ⇑f =ᶠ[𝓝 x] ⇑(r*g)) (hc : a x * r x = b x) :
    (act a (δ f)).val x = (act b (δ g)).val x := by
  have hd : (δ f).val x = (act r (δ g)).val x := by
    rw [δ_congr he,δ_mul,Submodule.coe_add,Pi.add_apply,add_eq_left]
    have hh : (δ r).val x = (0:L1).val x := hol_δ hr
    rw [act_congr (f:=g) rfl hh,act_zero_right]
    rfl
  rw [act_congr (f:=a) rfl hd,← act_mul]
  exact act_congr hc rfl

omit [FiniteDimensional ℂ E] in
theorem glue_rows (G : M → M₂)
    (hd : ∀ x, ∀ᶠ y in 𝓝 x, isUnitDet (G x) y)
    (he : ∀ x, ∀ᶠ y in 𝓝 x, ∀ i, ∃ r : Zf, ContMDiffAt CM 𝓘(ℂ) ∞ r y ∧
      (∀ j, ⇑(G x i j) =ᶠ[𝓝 y] ⇑(r * G y i j)) ∧
        ∀ j, cof (G x) i j y * r y = cof (G y) i j y) :
    ∃ A : A₂, ∀ x, LocalRows A (G x) x := by
  have hc (x : M) : ∀ᶠ y in 𝓝 x, ∀ i j,
      (rowA (G y) i j).val y = (rowA (G x) i j).val y := by
    filter_upwards [he x] with y hy i j
    rw [rowA,rowA,form_sum,form_sum]
    apply Finset.sum_congr rfl
    intro k _
    obtain ⟨r,hr,hr₁,hr₂⟩ := hy k
    exact (act_transition hr (hr₁ j) (hr₂ i)).symm
  let A (i j : Fin 2) : L1 := ⟨fun y ↦ (rowA (G y) i j).val y,
    (smooth_form_of_local (fun x ↦ ⟨rowA (G x) i j,(hc x).mono fun _ hy ↦ hy i j⟩)).mem_smoothBundleForms⟩
  exact ⟨A,fun x ↦ (hd x).and (hc x)⟩

end ComplexGeometry.SurfaceAnalysis.Twist
