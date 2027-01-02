module

public import ComplexGeometry.Surface.LinePair.Section.Connection
import ComplexGeometry.Surface.LinePair.Equation.FiniteSum
import ComplexGeometry.Surface.LinePair.Equation.Product
import ComplexGeometry.Surface.LinePair.Equation.Wedge
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Derivatives of rows and parallelism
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
theorem formRow_eq {s : V₂} {a b : Fin 2 → L1} {x : M}
    (h : ∀ j, (a j).val x = (b j).val x) :
    (formRow s a).val x = (formRow s b).val x := by
  simp only [formRow,form_sum]
  exact Finset.sum_congr rfl fun j _ ↦ act_congr rfl (h j)

omit [FiniteDimensional ℂ E] in
theorem formRow_zero {a : Fin 2 → L1} {x : M} (s : V₂)
    (h : ∀ j, (a j).val x = 0) :
    (formRow s a).val x = 0 := by
  rw [formRow,form_sum]
  apply Finset.sum_eq_zero
  intro j _
  have he : (a j).val x = (0:L1).val x := h j
  rw [act_congr (f:=s j) rfl he,act_zero_right]
  rfl

omit [FiniteDimensional ℂ E] in
theorem conn_A {G : M₂} {x : M} (h : isUnitDet G x)
    {A : A₂} (ha : ∀ i j, (A i j).val x = (rowA G i j).val x)
    (f : V₂) (r : Fin 2) :
    (formRow (G r) (conn A f)).val x = (δ (dot₂ (G r) f)).val x := by
  have hc : formRow (G r) (conn A f) =
      (∑ i, act (G r i) (δ (f i))) +
      ∑ j, act (f j) (formRow (G r) (fun k ↦ A k j)) := by
    simp only [formRow,conn,act_add_right,act_sum_right,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ act_comm _ _ _
  have hd : δ (dot₂ (G r) f) =
      (∑ i, act (G r i) (δ (f i))) + ∑ j, act (f j) (δ (G r j)) := by
    simp only [dot₂,δ_sum,δ_mul,Finset.sum_add_distrib]
  rw [hc,hd]
  simp only [Submodule.coe_add,Pi.add_apply,form_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ act_congr rfl ?_
  exact (formRow_eq (s:=G r) (fun k ↦ ha k j)).trans (rowA_left h r j)

omit [FiniteDimensional ℂ E] in
theorem parallel_iff {G : M₂} {x : M} (h : isUnitDet G x)
    {A : A₂} (ha : ∀ i j, (A i j).val x = (rowA G i j).val x) (f : V₂) :
    Parallel A f x ↔ ∀ r, (δ (dot₂ (G r) f)).val x = 0 := by
  simp_rw [← conn_A h ha]
  refine ⟨fun hp i ↦ formRow_zero _ hp, fun hp i ↦ ?_⟩
  rw [← rowA_right h]
  rw [form_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have he : (formRow (G j) (conn A f)).val x = (0:L1).val x := hp j
  rw [act_congr (f:=cof G j i) rfl he,act_zero_right]
  rfl

end ComplexGeometry.SurfaceAnalysis.Twist
