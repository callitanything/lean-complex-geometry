module

public import ComplexGeometry.Surface.LinePair.Coefficient.ChartCoefficient
public import ComplexGeometry.Surface.LinePair.Equation.Connection
import ComplexGeometry.Surface.LinePair.Coefficient.Components
import ComplexGeometry.Surface.LinePair.Equation.FiniteSum
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Values of the three-form on a local frame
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

def testThree (A : A₂) (s : V₂) (γ : Fin 2 → L2) (t : Zf) : L3 :=
  ∑ i, SmoothForm.wedge (conn A (fun j ↦ s j * t) i) (γ i)

omit [FiniteDimensional ℂ E] in
theorem test_three_values (b : Basis (Fin 2) ℂ E) {A : A₂} {s : V₂}
    {γ : Fin 2 → L2} (ha : ∀ i, AntiForm (γ i))
    {p : E → M} {z : E} (hp : ContMDiffAt CM CM ∞ p z)
    (hs : Parallel A s (p z)) {u v : E} (he : b.det ![u,v] = 1)
    {ℓ : E →L[ℂ] ℂ} (eu : ℓ u = 1) (ev : ℓ v = 0)
    {t : Zf} (ht : ∀ w, (δ t).val (p z) ![tr p z w] = (ℓ w).re) :
    let θ := cov p (testThree A s γ t) z
    let g := chartCoeff b s γ p z
    θ ![I • u,v,I • v] = 0 ∧ θ ![u,v,I • v] = 0 ∧
    θ ![u,I • u,I • v] = -g.re ∧ θ ![u,I • u,v] = -g.im := by
  have aux (i) := test_components (γ i) (δ t) (s i) (p z) (ha i) (tr p z u) (tr p z v)
    (by rw [ht,eu,one_re]) (by rw [← map_smul,ht,map_smul,eu];simp)
    (by rw [ht,ev,zero_re]) (by rw [← map_smul,ht,map_smul,ev];simp)
  have hc (i) :
      (SmoothForm.wedge (conn A (fun j ↦ s j * t) i) (γ i)).val (p z) =
      (SmoothForm.wedge (act (s i) (δ t)) (γ i)).val (p z) :=
    wedge_congr (parallel_mul hs t i) rfl
  have ht' : (testThree A s γ t).val (p z) =
      (SmoothForm.wedge (act (s 0) (δ t)) (γ 0)).val (p z) +
      (SmoothForm.wedge (act (s 1) (δ t)) (γ 1)).val (p z) := by
    rw [testThree,form_sum,Fin.sum_univ_two,hc 0,hc 1]
  have h₀ := aux 0
  have h₁ := aux 1
  dsimp only at h₀ h₁ ⊢
  simp only [chartCoeff_unit b s ha hp he,cov_three _ hp,map_smul,
    ht',Fin.sum_univ_two,_root_.add_apply]
  refine ⟨?_,?_,?_,?_⟩
  · erw [h₀.1,h₁.1,add_zero]
  · erw [h₀.2.1,h₁.2.1,add_zero]
  · erw [h₀.2.2.1,h₁.2.2.1,add_re,neg_add]
  · erw [h₀.2.2.2,h₁.2.2.2,add_im,neg_add]

end ComplexGeometry.SurfaceAnalysis.Twist
