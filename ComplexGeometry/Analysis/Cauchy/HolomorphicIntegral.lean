module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Integrating a joint holomorphic function over a real interval
-/

@[expose] public noncomputable section

open Filter Function Set Metric MeasureTheory
open scoped ContDiff Topology Interval

namespace ComplexGeometry

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- Allow a complex Banach space of parameters. The second argument
of the integrand is complexified only to get joint derivative continuity. -/
theorem differentiableAt_integral_of_joint {F : D × ℂ → ℂ} {x : D} {s : Set D}
    (hs : s ∈ 𝓝 x) {a b : ℝ}
    (h : ∀ y ∈ s, ∀ t ∈ [[a,b]], ContDiffAt ℂ 1 F (y,(t : ℂ))) :
    DifferentiableAt ℂ (fun y ↦ ∫ t in a..b, F (y,(t : ℂ))) x := by
  let i : D × ℝ → D × ℂ := fun p ↦ (p.1,p.2)
  have hi : Continuous i := continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
  have hder (y : D) (hy : y ∈ s) (t : ℝ) (ht : t ∈ [[a,b]]) :
      HasFDerivAt (fun u ↦ F (u,(t : ℂ)))
        ((fderiv ℂ F (y,(t : ℂ))).comp (ContinuousLinearMap.inl ℂ D ℂ)) y :=
    ((h y hy t ht).differentiableAt one_ne_zero).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_left y (t : ℂ))
  apply HasFDerivAt.differentiableAt
  apply intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℂ) (f := fun y t ↦ F (y,(t : ℂ))) hs
  · intro p hp
    have hc : ContinuousAt F (i p) := (h _ hp.1 _ hp.2).continuousAt
    exact (hc.comp hi.continuousAt).continuousWithinAt
  · exact fun t ht y hy ↦ (hder y hy t ht).differentiableAt.differentiableWithinAt
  · apply ContinuousOn.congr (f := fun p : D × ℝ ↦
      (fderiv ℂ F (i p)).comp (ContinuousLinearMap.inl ℂ D ℂ))
    · intro p hp
      have hc : ContinuousAt (fderiv ℂ F) (i p) := (h _ hp.1 _ hp.2).continuousAt_fderiv one_ne_zero
      have hc := hc.comp hi.continuousAt
      exact (hc.clm_comp continuousAt_const).continuousWithinAt
    · exact fun p hp ↦ (hder p.1 hp.1 p.2 hp.2).fderiv

end ComplexGeometry
