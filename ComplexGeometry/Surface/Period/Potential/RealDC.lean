module

public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Squared
public import ComplexGeometry.Surface.Period.Potential.Linearity
public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import TauCeti.Geometry.Manifold.Complex.DdbarForm.DC
public import ComplexGeometry.Surface.Period.Potential.SquareForm

/-!
# A primitive for the real complex differential
-/

@[expose] public noncomputable section

open Complex Module Filter Function Set TopologicalSpace TauCeti
open ComplexGeometry.SurfaceAnalysis.Pointwise
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace ComplexGeometry.SurfaceAnalysis.Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "J" => 𝓘(ℝ,E)

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

omit [FiniteDimensional ℂ E] in
theorem exists_real_dC {u : M → ℝ} (hu : ContMDiff J 𝓘(ℝ) ∞ u) :
    ∃ η : SmoothForm J M ℝ 1,
      (∀ x : M, ∀ v : E, η.val x ![v] = -(derivReal E u x (I • v) : ℝ)) ∧
      mextDeriv η.val = (2 : ℝ) • ddbarForm E u := by
  let f : SmoothForm J M ℂ 0 :=
    SmoothForm.ofFunction ⟨ofRealCLM ∘ u, ofRealCLM.contDiff.comp_contMDiff hu⟩
  have hf (x : M) : f.val x 0 = u x := by
    unfold f
    rw [SmoothForm.coe_ofFunction,RoughForm.ofFunction_apply]
    rfl
  let r := (ofComplexManifold E M).dC f
  refine ⟨SmoothForm.mapCoeff reCLM r,?_,?_⟩
  · intro x v
    rw [SmoothForm.coe_mapCoeff,RoughForm.mapCoeff_apply]
    change (r.val x ![v]).re = _
    unfold r
    rw [dC_apply_apply, ofComplexManifold_apply]
    rw [funext hf]
    change (-mvfderiv J (ofRealCLM ∘ u) x (I • v)).re = _
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      mfderiv_comp x (ofRealCLM.contMDiff (n:=∞) _ |>.mdifferentiableAt (by simp))
      ((hu x).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, ofRealCLM.fderiv]
    simp [derivReal]
    rfl
  · rw [← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mapCoeff]
    funext x
    ext v
    have he : v = ![v 0,v 1] := by funext k; fin_cases k <;> rfl
    rw [he, SmoothForm.coe_mapCoeff,RoughForm.mapCoeff_apply, Pi.smul_apply, smul_apply,smul_eq_mul]
    change ((mextDerivₗ J 1 r).val x ![v 0,v 1]).re = 2 * ddbarForm E u x ![v 0,v 1]
    have eq := ddbarForm_apply_eq_inv_two_smul_mextDerivₗ_dC_apply f hf x (v 0) (v 1)
    rw [smul_eq_mul, ← div_eq_inv_mul] at eq
    rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)] at eq
    unfold r
    rw [← eq]
    simp [mul_comm]

end ComplexGeometry.SurfaceAnalysis.Potentials
