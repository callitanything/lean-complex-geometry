module

public import ComplexGeometry.Analysis.Cousin.GrowthPartition
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Preserving a continuous majorant at a removable singularity
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti Metric MeasureTheory
open scoped Topology ComplexConjugate ContDiff

namespace ComplexGeometry.ProjectiveGrowth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

open Classical in
def fill (f : ℂ → V) : ℂ → V := update f 0 (limUnder (𝓝[≠] 0) f)

omit [NormedSpace ℂ V] in
theorem fill_of_ne {z : ℂ} (hz : z ≠ 0) (f : ℂ → V) : fill f z = f z :=
  update_of_ne hz _ _

theorem fill_bound [CompleteSpace V] {U : Set ℂ} (ho : IsOpen U) {f : ℂ → V} {b : ℂ → ℝ}
    (hb : Continuous b) (hf : ∀ z ∈ U, z ≠ 0 → AnalyticAt ℂ f z)
    (hn : ∀ z ∈ U, z ≠ 0 → ‖f z‖ ≤ b z) {w : ℂ} (hw : w ∈ U) :
    AnalyticAt ℂ (fill f) w ∧ ‖fill f w‖ ≤ b w := by
  by_cases hw' : w = 0
  · subst w
    let O := U ∩ {z | b z < b 0 + 1}
    have hO : IsOpen O := ho.inter (isOpen_lt hb continuous_const)
    have he : (0 : ℂ) ∈ O := ⟨hw,show b 0 < b 0 + 1 from lt_add_of_pos_right _ one_pos⟩
    have hd : DifferentiableOn ℂ f (O \ {0}) := fun z hz ↦
      (hf z hz.1.1 hz.2).differentiableAt.differentiableWithinAt
    have hM : BddAbove (norm ∘ f '' (O \ {0})) := by
      refine ⟨b 0 + 1,?_⟩
      rintro _ ⟨z,hz,rfl⟩
      exact (hn z hz.1.1 hz.2).trans (le_of_lt hz.1.2)
    have ha : AnalyticAt ℂ (fill f) 0 :=
      (Complex.differentiableOn_update_limUnder_of_bddAbove
        (hO.mem_nhds he) hd hM).analyticOnNhd hO 0 he
    refine ⟨ha,le_of_tendsto_of_tendsto (b := 𝓝[≠] (0 : ℂ))
      (ha.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds)
      (hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hw)] with z hz hz'
    change ‖fill f z‖ ≤ b z
    rw [fill_of_ne (show z ≠ 0 from hz)]
    exact hn z hz' hz
  · refine ⟨(hf w hw hw').congr ?_,by rw [fill_of_ne hw']; exact hn w hw hw'⟩
    filter_upwards [eventually_ne_nhds hw'] with z hz
    exact (fill_of_ne hz f).symm

theorem weight_inv {z : ℂ} (hz : z ≠ 0) :
    ‖z‖ * weight z⁻¹ = weight z := by
  rw [weight,weight,mul_max_of_nonneg _ _ (norm_nonneg _),mul_one,norm_inv,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),max_comm]

end ComplexGeometry.ProjectiveGrowth
