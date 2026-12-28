module

public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Normally convergent series in a finite-dimensional complex space

Restrict a uniformly summable family to complex coordinate lines and
apply the one-variable theorem followed by separate analyticity.
-/

public section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

theorem analyticAt_tsum_of_summable_norm [FiniteDimensional ℂ V]
    {ι : Type*} {u : ι → ℝ} {f : ι → V → W} {U : Set V} {p : V}
    (hp : p ∈ U) (ho : IsOpen U) (hu : Summable u)
    (hf : ∀ n x, x ∈ U → AnalyticAt ℂ (f n) x)
    (hb : ∀ n x, x ∈ U → ‖f n x‖ ≤ u n) :
    AnalyticAt ℂ (fun x ↦ ∑' n, f n x) p := by
  let E := Fin (Module.finrank ℂ V) → ℂ
  let e : V ≃L[ℂ] E := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  let g (y : E) := ∑' n, f n (e.symm y)
  let D := e.symm ⁻¹' U
  have hD : IsOpen D := ho.preimage e.symm.continuous
  have hc : ContinuousOn g D := continuousOn_tsum
    (f := fun n y ↦ f n (e.symm y))
    (fun n y hy ↦ ((hf n (e.symm y) hy).continuousAt.comp
      e.symm.continuous.continuousAt).continuousWithinAt) hu (fun n y hy ↦ hb n _ hy)
  have ha : AnalyticAt ℂ g (e p) := by
    apply hc.analyticAt_of_differentiableAt_update (hD.mem_nhds (by simpa [D] using hp))
    intro y hy i
    let L (t : ℂ) : E := update y i t
    have hL : Differentiable ℂ L := by
      apply differentiable_pi.mpr
      intro j
      by_cases he : j = i
      · subst j
        simp only [L,update_self]
        exact differentiable_id
      · simp only [L,update_of_ne he]
        exact differentiable_const _
    have hV := hD.preimage hL.continuous
    have hm : y i ∈ L ⁻¹' D := by simpa [L] using hy
    have hl := e.symm.differentiable.comp hL
    have ht := Complex.differentiableOn_tsum_of_summable_norm
      (F := fun n t ↦ f n (e.symm (L t))) hu (fun n t ht ↦
        ((hf n _ ht).differentiableAt.comp t (hl t)).differentiableWithinAt)
      hV (fun n t ht ↦ hb n _ ht)
    exact ht.differentiableAt (hV.mem_nhds hm)
  have ht := ha.comp (e.analyticAt p)
  simpa only [g,comp_def,e.symm_apply_apply] using ht

end ComplexGeometry
