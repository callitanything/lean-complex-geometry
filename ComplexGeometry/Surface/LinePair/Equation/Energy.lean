module

public import ComplexGeometry.Surface.LinePair.Equation.Primitive
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
public import ComplexGeometry.Surface.LinePair.Equation.Parallel
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import Mathlib.Analysis.Distribution.TemperateGrowth

/-!
# Vanishing of the energy and separation of the equations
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

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  (o : Manifold.Orientation 𝓘(ℝ,E) M (Fin (2+2)))

local notation "st₁" => (SmoothForm.hodgeStar o (k := 1) (l := 3) rfl)
local notation "st₃" => (SmoothForm.hodgeStar o (k := 3) (l := 1) rfl)

variable [T2Space M] [CompactSpace M]

omit [T2Space M] [CompactSpace M] in
theorem energy_nonneg (a : L1) :
    0 ≤ integralTopForm o (wedge a (st₁ a)).val := by
  have h := RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o a.val
  rw [inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o (k:=1) (l:=3) rfl a a] at h
  exact h

omit [T2Space M] in
theorem energy_zero (a : L1) :
    integralTopForm o (wedge a (st₁ a)).val = 0 ↔ a = 0 := by
  have ha : a ∈ compactlySupportedForms D M 1 :=
    (mem_compactlySupportedForms D).mpr (isClosed_tsupport _).isCompact
  have h := integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o
    (show 1+3=2+2 from rfl) ha
  rw [inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o (k:=1) (l:=3) rfl a a] at h
  exact h

theorem zero_of_primitive (a : Fin 2 → L1)
    (η : L3) (h : mextDerivₗ D 3 η = -(∑ i, wedge (a i) (st₁ (a i)))) :
    ∀ i, a i = 0 := by
  have he := integralTopForm_mextDeriv_eq_zero (n:=3) o
    ((-η).isSmoothForm.of_le (by simp)) (isClosed_tsupport _).isCompact
  rw [← mextDerivₗ_apply,map_neg,h,neg_neg, Fin.sum_univ_two, Submodule.coe_add] at he
  rw [integralTopForm_add o ((wedge (a 0) (st₁ (a 0))).isSmoothForm.of_le bot_le)
      ((wedge (a 1) (st₁ (a 1))).isSmoothForm.of_le bot_le)
      (isClosed_tsupport _).isCompact (isClosed_tsupport _).isCompact,
    add_eq_zero_iff_of_nonneg (energy_nonneg o _) (energy_nonneg o _),energy_zero,energy_zero] at he
  intro i
  fin_cases i
  · exact he.1
  · exact he.2

theorem separate (d : finrank ℂ E = 2)
    {A : A₂} (h : Flat A) (f : V₂) {γ : Fin 2 → L2} (hγ : ∀ i, AntiForm (γ i))
    (he : ∀ i, conn A f i + st₃ (dualDiff A γ i) = 0) :
    (∀ i, conn A f i = 0) ∧ ∀ i, dualDiff A γ i = 0 := by
  have e (i) : dualDiff A γ i = st₁ (conn A f i) := by
    have hi := congrArg st₁ (he i)
    rw [map_add,map_zero, hodgeStar_hodgeStar,show (-1:ℝ)^(3*1:ℕ) = -1 by norm_num] at hi
    have hm (a : L3) : (-1:ℝ) • a = -a := neg_one_smul ℝ a
    rw [hm, ← sub_eq_add_neg, sub_eq_zero] at hi
    exact hi.symm
  have hc := conn_primitive d h f hγ
  simp_rw [e] at hc
  have hv := zero_of_primitive o (conn A f) _ hc
  exact ⟨hv,fun i ↦ by rw [e,hv,map_zero]⟩

end ComplexGeometry.SurfaceAnalysis.Twist
