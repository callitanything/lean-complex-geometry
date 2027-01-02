module

public import ComplexGeometry.Surface.LinePair.Equation.Projection
public import ComplexGeometry.Surface.LinePair.Equation.AntiInvariant
import ComplexGeometry.Surface.LinePair.Equation.CrossTerms
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Scalar multiplication and the projected differential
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

omit [FiniteDimensional ℂ E] in
theorem scale_val {k : ℕ} (a : SmoothForm D M ℝ k) (r : SmoothForm D M ℝ 0) (x : M) :
    (wedge a r).val x = (r.val x 0 : ℝ) • (a.val x) := by
  ext v
  rw [wedge_apply_zero_right,smul_apply,smul_eq_mul,mul_comm]
  rfl

omit [FiniteDimensional ℂ E] in
theorem shift_left {k l : ℕ} (a : SmoothForm D M ℝ k) (b : SmoothForm D M ℝ l)
    (r : SmoothForm D M ℝ 0) : wedge (wedge a r) b = wedge (wedge a b) r := by
  apply Subtype.ext
  funext x
  rw [scale_val,coe_wedge,RoughForm.wedge_def,RoughForm.wedgeWith_apply',
    scale_val,coe_wedge,RoughForm.wedge_def,RoughForm.wedgeWith_apply',
    ContinuousAlternatingMap.pairedWedge_smul_left]

omit [FiniteDimensional ℂ E] in
theorem shift_right {k l : ℕ} (a : SmoothForm D M ℝ k) (b : SmoothForm D M ℝ l)
    (r : SmoothForm D M ℝ 0) : wedge a (wedge b r) = wedge (wedge a b) r := by
  apply Subtype.ext
  funext x
  rw [scale_val,coe_wedge,RoughForm.wedge_def,RoughForm.wedgeWith_apply',
    scale_val,coe_wedge,RoughForm.wedge_def,RoughForm.wedgeWith_apply',
    ContinuousAlternatingMap.pairedWedge_smul_right]

theorem act_shift (d : finrank ℂ E = 2) (f : Zf) (a b : L1)
    {γ : L2} (h : AntiForm γ) :
    wedge (wedge (act f a) b) γ = wedge (wedge a (act f b)) γ := by
  simp only [act,map_add,LinearMap.add_apply,shift_left,shift_right,rotate_cross d h]

omit [FiniteDimensional ℂ E] in
theorem dscale (a : L1) (r : SmoothForm D M ℝ 0) :
    mextDerivₗ D 1 (wedge a r) =
      wedge (mextDerivₗ D 1 a) r + wedge (mextDerivₗ D 0 r) a := by
  rw [mextDerivₗ_wedge a r]
  change wedge (mextDerivₗ D 1 a) r + (-1:ℝ)^1 • wedge a (mextDerivₗ D 0 r) = _
  have h (a : L2) : (-1:ℝ) • a = -a := neg_one_smul ℝ a
  rw [pow_one,h,swap11 a, neg_neg]

end ComplexGeometry.SurfaceAnalysis.Twist
