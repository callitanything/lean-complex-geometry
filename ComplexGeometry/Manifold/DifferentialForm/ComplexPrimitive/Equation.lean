module

public import ComplexGeometry.Manifold.DifferentialForm.ComplexPrimitive.Coefficient
public import ComplexGeometry.Surface.Period.Potential.CauchyRiemann
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# The coefficient equation for a prescribed defect
-/

@[expose] public noncomputable section

open Complex Filter Function Set TauCeti
open scoped Topology ContDiff Manifold
namespace ComplexGeometry.SurfaceAnalysis.Primitive

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a : (ι → ℂ) → (ι → ℂ) →L[ℝ] ℝ} {z : ι → ℂ} {u : (ι → ℂ) → ℂ}
theorem coefficient_ext
    (h : ∀ j : ι, conjWirtingerDeriv u z (Pi.single j (1:ℂ) : (ι → ℂ)) = coeff a (Pi.single j (1:ℂ) : (ι → ℂ)) z)
    (v : (ι → ℂ)) : conjWirtingerDeriv u z v = coeff a v z := by
  let b := (ofRealCLM.comp (a z)).complexAntilinearPart
  have hb (w : (ι → ℂ)) : b w = coeff a w z := by
    simp only [b,ContinuousLinearMap.complexAntilinearPart_apply,
      ContinuousLinearMap.comp_apply,ofRealCLM_apply,coeff]
    rw [Complex.real_smul]
    push_cast
    ring
  have hs : v = ∑ j, v j • (Pi.single j 1 : (ι → ℂ)) := by
    ext x : 1
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← hb,hs,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smulₛₗ,map_smulₛₗ,h,hb]

theorem coefficient_defect
    (h : ∀ j : ι, conjWirtingerDeriv u z (Pi.single j (1:ℂ) : (ι → ℂ)) = coeff a (Pi.single j (1:ℂ) : (ι → ℂ)) z)
    (v : (ι → ℂ)) :
    Potentials.defect (ι → ℂ) u z v = -(a z v) := by
  have he := congrArg Complex.re (coefficient_ext h v)
  rw [conjWirtingerDeriv_apply,smul_eq_mul,coeff] at he
  simp only [Potentials.defect,mfderiv_eq_fderiv]
  simp [mul_comm (2 : ℂ)⁻¹, ← div_eq_mul_inv] at he
  change (fderiv ℝ u z (I • v)).im - (fderiv ℝ u z v).re = -(a z v)
  linarith

end ComplexGeometry.SurfaceAnalysis.Primitive
