module

public import ComplexGeometry.Surface.LinePair.Coefficient.Area
public import ComplexGeometry.Surface.LinePair.Coefficient.CovariantDerivative
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar

/-!
# Coefficients of the form in complex coordinates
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

def topCoeff (b : Basis (Fin 2) ℂ E) (s : V₂) (γ : Fin 2 → L2) (x : M) : ℂ :=
  ∑ i, s i x * area (E:=E) ((γ i).val x) (b 0) (b 1)

def chartCoeff (b : Basis (Fin 2) ℂ E) (s : V₂) (γ : Fin 2 → L2)
    (p : E → M) (z : E) : ℂ :=
  ∑ i, s i (p z) * area (cov p (γ i) z) (b 0) (b 1)

variable {p : E → M} {z : E} {γ : Fin 2 → SmoothForm 𝓘(ℝ,E) M ℝ 2}

omit [FiniteDimensional ℂ E] in
theorem cov_anti {η : L2} (ha : AntiForm η) (hp : ContMDiffAt CM CM ∞ p z) :
    Anti (cov p η z) := by
  intro u v
  rw [cov_two η hp,cov_two η hp,map_smul,map_smul]
  exact ha (p z) _ _

omit [FiniteDimensional ℂ E] in
theorem cov_area (η : L2) (hp : ContMDiffAt CM CM ∞ p z) (u v : E) :
    area (cov p η z) u v = area (E:=E) (η.val (p z)) (tr p z u) (tr p z v) := by
  unfold area
  rw [cov_two η hp,cov_two η hp,map_smul]
  rfl

omit [FiniteDimensional ℂ E] in
theorem chartCoeff_det (b : Basis (Fin 2) ℂ E) (s : V₂)
    (ha : ∀ i, AntiForm (γ i)) (hp : ContMDiffAt CM CM ∞ p z) :
    chartCoeff b s γ p z = b.det (tr p z ∘ b) * topCoeff b s γ (p z) := by
  unfold chartCoeff topCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : tr p z ∘ b = ![tr p z (b 0),tr p z (b 1)] := by
    funext j
    fin_cases j <;> rfl
  rw [e,cov_area _ hp,area_det (E:=E) (ha i (p z)) b]
  ring

omit [FiniteDimensional ℂ E] in
theorem chartCoeff_unit (b : Basis (Fin 2) ℂ E) (s : V₂)
    (ha : ∀ i, AntiForm (γ i)) (hp : ContMDiffAt CM CM ∞ p z)
    {u v : E} (he : b.det ![u,v] = 1) :
    chartCoeff b s γ p z =
      ∑ i, s i (p z) * area (E:=E) ((γ i).val (p z)) (tr p z u) (tr p z v) := by
  unfold chartCoeff
  apply Finset.sum_congr rfl
  intro i _
  rw [← cov_area _ hp,area_det (cov_anti (ha i) hp) b u v,he,one_mul]

omit [FiniteDimensional ℂ E] in
theorem chartCoeff_diff (b : Basis (Fin 2) ℂ E) (s : V₂) (γ : Fin 2 → L2)
    (hp : ContMDiffAt CM CM ∞ p z) : DifferentiableAt ℝ (chartCoeff b s γ p) z := by
  unfold chartCoeff
  refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.mul ?_ ?_
  · have h := (s i).contMDiff.contMDiffAt.comp z (contMDiffAt_real hp)
    exact (contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)
  · have h := ((cov_smooth (γ i) hp).differentiableAt (by simp)).hasFDerivAt
    let a (v : E) (y : E) := cov p (γ i) y ![v,b 1]
    have h₁ (v : E) : DifferentiableAt ℝ (a v) z :=
      (h.continuousAlternatingMap_apply_const ![v,b 1]).differentiableAt
    have e : (fun y ↦ area (cov p (γ i) y) (b 0) (b 1)) =
        (fun y ↦ (a (b 0) y : ℂ) - I * (a (I • b 0) y : ℂ)) := by
      funext y; apply Complex.ext <;> simp [a,area]
    rw [e]
    exact (ofRealCLM.differentiableAt.comp z (h₁ _)).sub
      ((ofRealCLM.differentiableAt.comp z (h₁ _)).const_mul I)

end ComplexGeometry.SurfaceAnalysis.Twist
