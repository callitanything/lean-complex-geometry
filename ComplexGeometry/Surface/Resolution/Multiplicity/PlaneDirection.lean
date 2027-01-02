module

import ComplexGeometry.Surface.Resolution.Equation.PlaneInverse
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import ComplexGeometry.Surface.Blowup.PointIncidence
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.Analysis.Cauchy.ParameterDivision

/-!
# The divided coordinate change on a blow-up chart
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace PointBlowup

variable {f g : ℂ × ℂ → ℂ × ℂ} {c d : Bool} {z : ℂ}

/-- The coordinate vector divided by the exceptional parameter.
Its value on the exceptional line is given by the derivative. -/
def liftedDirection (f : ℂ × ℂ → ℂ × ℂ) (c : Bool) (p : ℂ × ℂ) : ℂ × ℂ :=
  dslope (fun w ↦ f (model c (w,p.2))) 0 p.1

theorem analyticAt_liftedDirection (hf : AnalyticAt ℂ f 0) (c : Bool) (z : ℂ) :
    AnalyticAt ℂ (liftedDirection f c) (0,z) := by
  have hw (p : ℂ × ℂ) : AnalyticAt ℂ Prod.swap p := analyticAt_snd.prod analyticAt_fst
  have h : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ f (model c q.swap)) (z,0) :=
    hf.comp_of_eq ((analyticAt_model c _).comp (hw _)) ((model_eq_zero _ _).mpr rfl)
  exact (analyticAt_dslope_snd h).comp_of_eq (hw _) rfl

theorem smul_liftedDirection (h0 : f 0 = 0) (c : Bool) (p : ℂ × ℂ) :
    p.1 • liftedDirection f c p = f (model c p) := by
  simpa only [liftedDirection,sub_zero,(model_eq_zero c (0,p.2)).mpr rfl,h0,Prod.mk.eta]
    using sub_smul_dslope (fun w ↦ f (model c (w,p.2))) 0 p.1

theorem liftedDirection_zero (hf : AnalyticAt ℂ f 0) (c : Bool) (z : ℂ) :
    liftedDirection f c (0,z) = fderiv ℂ f 0 (model c (1,z)) := by
  have ha : HasDerivAt (fun w ↦ model c (w,z)) (model c (1,z)) 0 := by
    rw [show (fun w ↦ model c (w,z)) = (fun w : ℂ ↦ w • model c (1,z)) from
      funext fun w ↦ model_smul c w z]
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℂ)).smul_const (model c (1,z))
  have hd : HasFDerivAt f (fderiv ℂ f 0) (model c (0,z)) := by
    rw [(model_eq_zero c _).mpr rfl]
    exact hf.differentiableAt.hasFDerivAt
  unfold liftedDirection
  rw [dslope_same]
  exact (hd.comp_hasDerivAt (f := fun w ↦ model c (w,z)) 0 ha).deriv

theorem liftedDirection_ne_zero
    (hf : IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ f 0)
    (c : Bool) (z : ℂ) : liftedDirection f c (0,z) ≠ 0 := by
  rw [liftedDirection_zero (analyticAt_plane hf.contMDiffAt)]
  have hi : Injective (fderiv ℂ f 0) := by
    have h : Injective (mfderiv 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) f 0) :=
      (hf.mfderivToContinuousLinearEquiv (by simp)).injective
    rw [mfderiv_eq_fderiv] at h
    exact h
  exact fun h ↦ one_ne_zero ((model_eq_zero c _).mp (hi (h.trans (map_zero _).symm)))

end PointBlowup

end ComplexGeometry
