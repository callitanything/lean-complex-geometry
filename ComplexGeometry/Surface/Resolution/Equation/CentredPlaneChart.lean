module

public import ComplexGeometry.Surface.Blowup.PointIncidence
public import ComplexGeometry.Topology.PointReplacement.ReplacementMap

/-!
# Coordinates centred at a point of a complex surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)

def centredChart : OpenPartialHomeomorph X (ℂ × ℂ) :=
  (chartAt E a).transHomeomorph ((Homeomorph.subRight (chartAt E a a)).trans e.toHomeomorph)

theorem centredChart_apply (x : X) :
    centredChart e a x = e (chartAt E a x - chartAt E a a) := rfl

theorem centredChart_symm_apply (z : ℂ × ℂ) :
    (centredChart e a).symm z = (chartAt E a).symm (e.symm z + chartAt E a a) := rfl

@[simp] theorem mem_centredChart_source : a ∈ (centredChart e a).source :=
  mem_chart_source E a

@[simp] theorem centredChart_self : centredChart e a a = 0 := by
  simp [centredChart_apply]

@[simp] theorem zero_mem_centredChart_target : 0 ∈ (centredChart e a).target :=
  centredChart_self e a ▸ (centredChart e a).map_source (mem_centredChart_source e a)

theorem centredChart_eq_zero {x : X} (hx : x ∈ (centredChart e a).source) :
    centredChart e a x = 0 ↔ x = a := by
  rw [← centredChart_self e a]
  exact (centredChart e a).injOn.eq_iff hx (mem_centredChart_source e a)

theorem centredChart_symm_eq {z : ℂ × ℂ} (hz : z ∈ (centredChart e a).target) :
    (centredChart e a).symm z = a ↔ z = 0 := by
  rw [← centredChart_eq_zero e a ((centredChart e a).map_target hz),
    (centredChart e a).right_inv hz]

variable [IsManifold 𝓘(ℂ, E) ∞ X]

theorem contMDiffAt_centredChart {x : X} (hx : x ∈ (centredChart e a).source) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ × ℂ) ∞ (centredChart e a) x := by
  have hc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E a) x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas a) hx
  exact (contMDiffAt_iff_contDiffAt.mpr e.contDiff.contDiffAt).comp x
    (hc.sub_const (chartAt E a a))

theorem contMDiffAt_centredChart_symm {z : ℂ × ℂ} (hz : z ∈ (centredChart e a).target) :
    ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ (centredChart e a).symm z := by
  have hc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E a).symm
      (e.symm z + chartAt E a a) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas a) hz
  have hh : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ (fun p ↦ e.symm p + chartAt E a a) z :=
    contMDiffAt_iff_contDiffAt.mpr (e.symm.contDiff.contDiffAt.add contDiffAt_const)
  change ContMDiffAt _ _ _ ((chartAt E a).symm ∘ (fun p ↦ e.symm p + chartAt E a a)) z
  exact hc.comp z hh

theorem contMDiffAt_direction {x : X} (hx : x ∈ (centredChart e a).source) (hne : x ≠ a) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (slope ∘ centredChart e a) x :=
  (contMDiffAt_slope (mt (centredChart_eq_zero e a hx).mp hne)).comp x
    (contMDiffAt_centredChart e a hx)

end PointBlowup

end ComplexGeometry
