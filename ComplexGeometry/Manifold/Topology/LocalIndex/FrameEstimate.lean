module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# A relative estimate for a continuous change of frame
-/

public noncomputable section

open Filter Function Metric Module Set Topology
namespace ComplexGeometry

namespace SurfaceIndex

variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] [TopologicalSpace X]

omit [FiniteDimensional ℂ F] in
theorem eventually_sub_lt {x : X} {A : X → E →L[ℂ] F}
    (hc : ContinuousAt A x) (hb : Bijective (A x)) :
    ∀ᶠ y in 𝓝 x, ∀ v : E, v ≠ 0 → ‖A y v - A x v‖ < ‖A x v‖ := by
  let L := (LinearEquiv.ofBijective (A x).toLinearMap hb).toContinuousLinearEquiv
  let B (y : X) := (A y - A x).comp L.symm.toContinuousLinearMap
  have hB : ContinuousAt B x :=
    (hc.sub continuousAt_const).clm_comp continuousAt_const
  have hzero : B x = 0 := by simp [B]
  filter_upwards [hB.norm.eventually_lt (continuousAt_const (y := (1 : ℝ)))
    (by rw [hzero, norm_zero]; exact zero_lt_one)] with y hy
  intro v hv
  have hpos : 0 < ‖A x v‖ := norm_pos_iff.mpr fun h ↦ hv (hb.1 (h.trans (map_zero _).symm))
  have he : B y (A x v) = A y v - A x v := by
    change (A y - A x) (L.symm (L v)) = _
    rw [L.symm_apply_apply]; rfl
  rw [← he]
  exact ((B y).le_opNorm _).trans_lt (mul_lt_of_lt_one_left hpos hy)

theorem eventually_injective {x : E} {u : E → F} (hu : AnalyticAt ℂ u x)
    (hb : Bijective (fderiv ℂ u x)) :
    ∀ᶠ y in 𝓝 x, Injective (fderiv ℂ u y) := by
  let := FiniteDimensional.completeSpace ℂ F
  filter_upwards [eventually_sub_lt hu.fderiv.continuousAt hb] with y hy
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hne
  have h := hy v hne
  rw [hv, zero_sub, norm_neg] at h
  exact lt_irrefl _ h

end SurfaceIndex
end ComplexGeometry
