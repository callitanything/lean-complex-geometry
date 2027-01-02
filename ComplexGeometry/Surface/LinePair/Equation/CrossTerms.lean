module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Signs of the mixed wedge products
-/

@[expose] public noncomputable section

open TauCeti Module Bundle Function Manifold
open scoped Manifold RealInnerProductSpace ContDiff
namespace ComplexGeometry.SurfaceAnalysis.Twist

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "D" => 𝓘(ℝ,E)

open SmoothForm

omit [FiniteDimensional ℝ E] in
theorem assoc112 (a b : SmoothForm D M ℝ 1) (c : SmoothForm D M ℝ 2) :
    wedge (wedge a b) c = wedge a (wedge b c) := by
  apply Subtype.ext
  funext x
  ext v
  simp only [coe_wedge,RoughForm.wedge_def,RoughForm.wedgeWith_apply']
  let f := ContinuousLinearMap.mul ℝ ℝ
  exact ContinuousAlternatingMap.pairedWedge_assoc f f f f f.continuous₂ f.continuous₂
    f.continuous₂ f.continuous₂ (fun a b c ↦ mul_assoc a b c) (a.val x) (b.val x) (c.val x) v

omit [FiniteDimensional ℝ E] in
theorem swap11 (a b : SmoothForm D M ℝ 1) :
    wedge a b = -wedge b a := by
  apply Subtype.ext
  funext x
  ext v
  rw [show v = ![v 0,v 1] by ext i; fin_cases i <;> rfl]
  simp only [Submodule.coe_neg,Pi.neg_apply,neg_apply,wedge_apply_one_one]
  ring

end ComplexGeometry.SurfaceAnalysis.Twist
