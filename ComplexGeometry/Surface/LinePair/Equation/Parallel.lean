module

public import ComplexGeometry.Surface.LinePair.Equation.Connection
public import ComplexGeometry.Surface.LinePair.Equation.AntiInvariant
import ComplexGeometry.Surface.LinePair.Equation.CrossTerms
import ComplexGeometry.Surface.LinePair.Equation.FiniteSum
import ComplexGeometry.Surface.LinePair.Equation.Scalars
import ComplexGeometry.Surface.LinePair.Equation.Wedge
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Differentiating a parallel cross term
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

def IsFrame (A : A₂) (S : Fin 2 → V₂) (x : M) : Prop :=
  (∀ᶠ y in 𝓝 x, ∀ j, Parallel A (S j) y) ∧
    ∀ f : V₂, ∃ t : V₂, ∀ i, (f i : M → ℂ) =ᶠ[𝓝 x] frameVec S t i

def Flat (A : A₂) : Prop := ∀ x : M, ∃ S, IsFrame A S x

omit [FiniteDimensional ℂ E] in
theorem frame_expansion {A : A₂} {S : Fin 2 → V₂} {x : M}
    (h : IsFrame A S x) (f : V₂) :
    ∃ t : V₂, ∀ᶠ y in 𝓝 x, ∀ i, (conn A f i).val y =
      (∑ j, act (S j i) (δ (t j)) : L1).val y := by
  obtain ⟨t,ht⟩ := h.2 f
  refine ⟨t,?_⟩
  have hr : ∀ᶠ y in 𝓝 x, ∀ i, (f i : M → ℂ) =ᶠ[𝓝 y] frameVec S t i :=
    eventually_all.mpr fun i ↦ (ht i).eventuallyEq_nhds
  filter_upwards [h.1,hr] with y hy hf i
  exact (conn_congr A hf i).trans (conn_frame hy t i)

theorem parallel_cross (d : finrank ℂ E = 2) {A : A₂} {s : V₂} {x : M}
    (h : Parallel A s x) (t : Zf) (i : Fin 2) {γ : L2} (hγ : AntiForm γ) :
    (wedge (mextDerivₗ D 1 (act (s i) (δ t))) γ).val x =
      (∑ j, wedge (act (s j) (δ t)) (wedge (A i j) γ) : L4).val x := by
  rw [d_act_δ d hγ]
  have he : (δ (s i)).val x = (-(∑ j, act (s j) (A i j)) : L1).val x := h.eq i
  rw [wedge_congr (wedge_congr he (rfl : (δ t).val x = _)) (rfl : γ.val x = _)]
  have hu (a : L1) : wedge (wedge (-a) (δ t)) γ = wedge (wedge (δ t) a) γ := by
    rw [map_neg,LinearMap.neg_apply,swap11,neg_neg]
  rw [hu]
  simp only [map_sum,LinearMap.sum_apply]
  rw [form_sum,form_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← act_shift d _ _ _ hγ,assoc112]

theorem conn_cross (d : finrank ℂ E = 2) {A : A₂} (h : Flat A) (f : V₂)
    (i : Fin 2) {γ : L2} (hγ : AntiForm γ) :
    wedge (mextDerivₗ D 1 (conn A f i)) γ =
      ∑ j, wedge (conn A f j) (wedge (A i j) γ) := by
  apply Subtype.ext
  funext x
  obtain ⟨S,hS⟩ := h x
  obtain ⟨t,ht⟩ := frame_expansion hS f
  have hu (j : Fin 2) : ∀ᶠ y in 𝓝 x, (conn A f j).val y = (∑ k, act (S k j) (δ (t k)) : L1).val y :=
    by filter_upwards [ht] with y hy using hy j
  have hv : (mextDerivₗ D 1 (conn A f i)).val x =
      (mextDerivₗ D 1 (∑ k, act (S k i) (δ (t k)))).val x := by
    rw [mextDerivₗ_apply,mextDerivₗ_apply]
    exact mextDeriv_congr_of_eventuallyEq (hu i)
  rw [wedge_congr hv (rfl : γ.val x = _)]
  simp only [map_sum,LinearMap.sum_apply,form_sum]
  simp_rw [fun k ↦ parallel_cross d (hS.1.self_of_nhds k) (t k) i hγ,form_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← wedge_congr (b:=conn A f j) (hu j).self_of_nhds.symm (rfl : (wedge (A i j) γ).val x = _)]
  simp only [map_sum,LinearMap.sum_apply,form_sum]

end ComplexGeometry.SurfaceAnalysis.Twist
