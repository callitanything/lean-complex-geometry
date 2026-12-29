module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Complex primitives for closed holomorphic one-forms on convex opens
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A complex-valued closed one-form with complex-linear coefficients
has a complex-differentiable primitive on a convex open set. -/
theorem exists_complex_primitive_of_symmetric {s : Set E} (hs : Convex ℝ s) (ho : IsOpen s)
    {ω : E → E →L[ℂ] ℂ} (hω : DifferentiableOn ℂ ω s)
    (hd : ∀ z ∈ s, ∀ x y, fderiv ℂ ω z x y = fderiv ℂ ω z y x) :
    ∃ f : E → ℂ, ∀ z ∈ s, HasFDerivAt f (ω z) z := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ E ℂ ℝ ℝ
  have h (z) (hz : z ∈ s) : HasFDerivAt (R ∘ ω)
      (R.comp ((fderiv ℂ ω z).restrictScalars ℝ)) z :=
    R.hasFDerivAt.comp z
      ((hω.differentiableAt (ho.mem_nhds hz)).hasFDerivAt.restrictScalars ℝ)
  obtain ⟨f, hf⟩ := hs.exists_forall_hasFDerivAt_of_fderiv_symmetric ho
    (fun z hz ↦ (h z hz).differentiableAt.differentiableWithinAt) (by
      intro z hz x y
      rw [(h z hz).fderiv]
      exact hd z hz x y)
  exact ⟨f, fun z hz ↦ hasFDerivAt_of_restrictScalars ℝ (hf z hz) rfl⟩

end ComplexGeometry
