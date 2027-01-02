module

public import ComplexGeometry.Analysis.Gluing.Normal.InverseCoefficients
import ComplexGeometry.Analysis.Gluing.Arc.AnalyticArc
import ComplexGeometry.Analysis.Gluing.Arc.ConvergentArc

/-!
# Joint analyticity and normal derivative at infinity
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti Metric MeasureTheory
open scoped Topology ComplexConjugate ContDiff

namespace ComplexGeometry.ProjectiveGrowth

open SeriesMajorant

namespace LinearPatches

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {A : Cover ι} {J : LinearPatches A V}

namespace Changes

variable (G : Changes J) {b : ℕ → ℝ} {a : ℕ → ι → ℂ → V} {n : ℕ}

namespace Solution

variable {G} {P : J.NegativeNormal} (S : G.Solution P) {i j : ι} {z t : ℂ}

variable [CompleteSpace V] {U : Set ℂ} {w : ℂ}
variable (ho : IsOpen U) (hU : ∀ w ∈ U, w ≠ 0 → w⁻¹ ∈ A.U i)

include ho hU

theorem analytic_inverseValue (hw : w ∈ U) (ht : ‖t‖ * (S.scale * weight w) < 1) :
    AnalyticAt ℂ (uncurry (S.inverseValue i)) (w,t) :=
  analyticAt_arc_sum (a := S.invCoeff i) (d := fun x ↦ S.scale * weight x)
    ho (continuous_const.mul (continuous_const.max continuous_norm)) hw ht
    (fun _ hx n ↦ (S.invCoeff_bound ho hU hx n).1)
    (fun _ hx n ↦ (S.invCoeff_bound ho hU hx n).2)

theorem norm_inverseValue (hw : w ∈ U) (ht : ‖t‖ * (S.scale * weight w) ≤ 1/2) :
    ‖S.inverseValue i w t‖ ≤ 2 * (‖t‖ * (S.scale * weight w)) :=
  arc_norm_sum (mul_pos S.scale_pos (weight_pos w))
    (fun n ↦ (S.invCoeff_bound ho hU hw n).2) (S.invCoeff_zero _ _) ht

theorem inverse_first (hw : w ∈ U) :
    fderiv ℂ (S.inverseValue i w) 0 1 = S.invCoeff i w 1 :=
  arc_first (mul_pos S.scale_pos (weight_pos w)) (fun n ↦ (S.invCoeff_bound ho hU hw n).2)

theorem inverse_normal (hw : w ∈ U) (L : ℂ → V →ₗ[ℂ] ℂ)
    (hc : ContinuousAt (fun v ↦ L v (S.invCoeff i v 1)) w)
    (he : ∀ v ∈ U, v ≠ 0 → ∀ y, L v (v • y) = P.project i v⁻¹ y) :
    L w (fderiv ℂ (S.inverseValue i w) 0 1) = 1 := by
  rw [S.inverse_first ho hU hw]
  have hx (v : ℂ) (hv : v ∈ U) (hv' : v ≠ 0) : L v (S.invCoeff i v 1) = 1 := by
    rw [S.invCoeff_ne i hv',pow_one,he v hv hv',S.normal (hU v hv hv')]
  by_cases h : w = 0
  · subst w
    have ht : Tendsto (fun v ↦ L v (S.invCoeff i v 1)) (𝓝[≠] 0) (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hw)] with v hv hv'
      exact (hx v hv' hv).symm
    exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) ht
  · exact hx w hw h

end Solution

end Changes

end LinearPatches

end ComplexGeometry.ProjectiveGrowth
