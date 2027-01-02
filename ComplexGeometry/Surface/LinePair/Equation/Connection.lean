module

public import ComplexGeometry.Surface.LinePair.Equation.FiniteSum
public import ComplexGeometry.Surface.LinePair.Equation.Projection
public import ComplexGeometry.Surface.LinePair.Equation.Product
public import ComplexGeometry.Surface.LinePair.Equation.Wedge
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Sheaves.Init

/-!
# A connection in a smooth frame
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

def conn (A : A₂) (f : V₂) (i : Fin 2) : L1 :=
  δ (f i) + ∑ j, act (f j) (A i j)

def dualDiff (A : A₂) (γ : Fin 2 → L2) (j : Fin 2) : L3 :=
  mextDerivₗ D 2 (γ j) - ∑ i, wedge (A i j) (γ i)

def Parallel (A : A₂) (s : V₂) (x : M) : Prop :=
  ∀ i, (conn A s i).val x = 0

omit [FiniteDimensional ℂ E] in
theorem Parallel.eq {A : A₂} {s : V₂} {x : M} (h : Parallel A s x) (i) :
    (δ (s i)).val x = -(∑ j, act (s j) (A i j) : L1).val x :=
  eq_neg_of_add_eq_zero_left (h i)

def frameVec (S : Fin 2 → V₂) (t : V₂) (i : Fin 2) : Zf :=
  ∑ j, S j i * t j

omit [FiniteDimensional ℂ E] in
theorem δ_congr {f g : Zf} {x : M} (h : (f : M → ℂ) =ᶠ[𝓝 x] g) :
    (δ f).val x = (δ g).val x := by
  ext v
  rw [show v = ![v 0] by ext j; fin_cases j; rfl]
  erw [δ_apply, δ_apply]
  unfold defect
  rw [h.mfderiv_eq]
  rfl

omit [FiniteDimensional ℂ E] in
theorem conn_congr (A : A₂) {f g : V₂} {x : M}
    (h : ∀ i, (f i : M → ℂ) =ᶠ[𝓝 x] g i) (i) :
    (conn A f i).val x = (conn A g i).val x := by
  simp only [conn,Submodule.coe_add,Pi.add_apply,δ_congr (h i),form_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ act_congr (h j).eq_of_nhds rfl

omit [FiniteDimensional ℂ E] in
theorem conn_frame {A : A₂} {S : Fin 2 → V₂} {x : M}
    (h : ∀ j, Parallel A (S j) x) (t : V₂) (i : Fin 2) :
    (conn A (frameVec S t) i).val x = (∑ j, act (S j i) (δ (t j)) : L1).val x := by
  have he : conn A (frameVec S t) i =
      (∑ j, act (S j i) (δ (t j))) + ∑ j, act (t j) (conn A (S j) i) := by
    simp only [conn,frameVec,δ_sum,δ_mul,Finset.sum_add_distrib,act_add_right,act_sum,act_sum_right]
    rw [add_assoc,Finset.sum_comm (f:=fun j k ↦ act (S k j * t k) (A i j))]
    simp only [act_mul]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ act_comm _ _ _
  rw [he, Submodule.coe_add, Pi.add_apply, add_eq_left]
  rw [form_sum]
  apply Finset.sum_eq_zero
  intro j _
  have hz : (conn A (S j) i).val x = (0:L1).val x := h j i
  rw [act_congr (f:=t j) rfl hz,act_zero_right]
  rfl

end ComplexGeometry.SurfaceAnalysis.Twist
