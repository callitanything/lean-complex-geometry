module

public import ComplexGeometry.Surface.LinePair.Equation.AntiInvariant
public import ComplexGeometry.Surface.LinePair.Equation.Projection
public import ComplexGeometry.Surface.Period.Potential.Linearity
import ComplexGeometry.Surface.LinePair.Equation.Scalars
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.Surface.LinePair.Equation.Energy
import Mathlib.Analysis.Distribution.TemperateGrowth

/-!
# The anti-invariant residual and its transformation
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
  {o : Manifold.Orientation 𝓘(ℝ,E) M (Fin (2+2))}

local notation "st₁" => (SmoothForm.hodgeStar o (k := 1) (l := 3) rfl)
local notation "st₃" => (SmoothForm.hodgeStar o (k := 3) (l := 1) rfl)

open SeibergWitten
local notation "L0" => SmoothForm D M ℝ 0
local notation "W" => (L0 × selfDualForms o)
variable (hJ : (SmoothAlmostComplexStructure.ofComplexManifold E M).IsCompatibleOrientation o)
local notation "OM" => (SmoothAlmostComplexStructure.kahlerTwoForm J₀ hJ.inner_apply_apply)

def scalar (p : W) : Zf :=
  ⟨pair (fun x ↦ p.1.val x 0) (fun x ↦ (phase hJ p.2).val x 0), by
    have h := p.1.contMDiff_apply_zero
    have k := (phase hJ p.2).contMDiff_apply_zero
    exact fun x ↦ smooth_pair (h x) (k x)⟩

@[simp] theorem real_scalar (p : W) : real₀ (scalar hJ p) = p.1 := by
  apply Subtype.ext
  funext x
  ext v
  rw [Subsingleton.elim v 0, real₀_apply]
  rfl

@[simp] theorem imag_scalar (p : W) : imag₀ (scalar hJ p) = phase hJ p.2 := by
  apply Subtype.ext
  funext x
  ext v
  rw [Subsingleton.elim v 0, imag₀_apply]
  rfl

theorem scalar_residual (p : W) (hf : scalar hJ p = 0)
    (hg : residual hJ p.2 = 0) : p = 0 := by
  have hu : p.1 = 0 := by
    rw [← real_scalar hJ p,hf]
    apply Subtype.ext
    funext x
    ext v
    rw [Subsingleton.elim v 0, real₀_apply]
    rfl
  have ht : phase hJ p.2 = 0 := by
    rw [← imag_scalar hJ p,hf]
    apply Subtype.ext
    funext x
    ext v
    rw [Subsingleton.elim v 0,imag₀_apply]
    rfl
  rw [residual_apply,ht,map_zero,sub_zero] at hg
  exact Prod.ext hu (Subtype.ext ((smul_eq_zero.mp hg).resolve_left (by positivity)))

theorem residual_anti_form (p : W) : AntiForm (residual hJ p.2) := by
  intro x a b
  have h := residual_anti hJ p.2 x a b
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply,
      SmoothAlmostComplexStructure.ofComplexManifold_apply] at h
  exact h

theorem phase_mul (t : L0) (p : W) :
    phase hJ (deformationTargetMulRight o t p).2 = wedge (phase hJ p.2) t := by
  change (Real.sqrt 2 / 2) • innerZeroForm o OM ((deformationTargetMulRight o t p).2.val) =
    wedge ((Real.sqrt 2 / 2) • innerZeroForm o OM p.2.val) t
  rw [coe_deformationTargetMulRight_apply_snd,innerZeroForm_def,innerZeroForm_def,
    hodgeStar_wedge_zero_right,shift_right,hodgeStar_wedge_zero_right,map_smul,LinearMap.smul_apply]

theorem residual_mul (t : L0) (p : W) :
    residual hJ (deformationTargetMulRight o t p).2 = wedge (residual hJ p.2) t := by
  rw [residual_apply,residual_apply,phase_mul,coe_deformationTargetMulRight_apply_snd,
    shift_right,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply]

end ComplexGeometry.SurfaceAnalysis.Twist
