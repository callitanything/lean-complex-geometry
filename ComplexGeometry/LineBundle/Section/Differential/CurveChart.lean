module

public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Curve.Germ.CurveOrder

/-!
# Sections and their derivatives in a preferred curve chart
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  {ι : Type*} {L : LineCocycle ℂ B ι}

/-- Local expression using both the chart and the chosen frame at `b`. -/
def sectionChart (s : L.sections) (b : B) : ℂ → ℂ :=
  L.coeff s.val (L.indexAt b) ∘ (chartAt ℂ b).symm

theorem sectionChart_center (s : L.sections) (b : B) :
    sectionChart s b (chartAt ℂ b b) = s.val b := by
  rw [sectionChart, comp_apply, (chartAt ℂ b).left_inv (mem_chart_source ℂ b),
    L.coeff_indexAt]

theorem analyticAt_sectionChart [IsManifold 𝓘(ℂ) ∞ B] (s : L.sections) (b : B) :
    AnalyticAt ℂ (sectionChart s b) (chartAt ℂ b b) :=
  (analyticAt_symm_curveChart_iff b (mem_chart_source ℂ b)).mpr
    (L.mem_sections_iff_at_index.mp s.property b)

theorem deriv_sectionChart (s : L.sections) (b : B) :
    deriv (sectionChart s b) (chartAt ℂ b b) = sectionDifferential s b 1 := by
  have h := ((L.mem_sections_iff_at_index.mp s.property b).mdifferentiableAt
    (by simp)).hasMFDerivAt.2
  rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h
  exact h.hasDerivAt.deriv

theorem sectionChart_ratio (v s : L.sections) (b : B) :
    (fun z ↦ sectionChart v b z / sectionChart s b z) =ᶠ[𝓝 (chartAt ℂ b b)]
      fun z ↦ v.val ((chartAt ℂ b).symm z) / s.val ((chartAt ℂ b).symm z) := by
  have ho := (L.domain (L.indexAt b)).isOpen.mem_nhds (L.mem_domain b)
  have ht := (chartAt ℂ b).continuousAt_symm ((chartAt ℂ b).map_source (mem_chart_source ℂ b)) |>.tendsto
  rw [(chartAt ℂ b).left_inv (mem_chart_source ℂ b)] at ht
  filter_upwards [ht.eventually ho] with z hz
  exact mul_div_mul_left _ _ (L.factor_ne_zero (L.mem_domain _) hz)

end LineCocycle

end ComplexGeometry
