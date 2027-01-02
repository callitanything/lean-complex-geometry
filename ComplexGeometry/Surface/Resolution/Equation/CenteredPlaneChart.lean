module

public import ComplexGeometry.Surface.Blowup.PointDirections
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Coordinates centered at a point of a complex surface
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

/-- The preferred chart at `a`, translated to send `a` to the origin and expressed in the coordinates `e`. -/
def centeredChart : OpenPartialHomeomorph X (ℂ × ℂ) :=
  (chartAt E a).transHomeomorph ((Homeomorph.subRight (chartAt E a a)).trans e.toHomeomorph)

theorem centeredChart_apply (x : X) :
    centeredChart e a x = e (chartAt E a x - chartAt E a a) := rfl

theorem centeredChart_symm_apply (z : ℂ × ℂ) :
    (centeredChart e a).symm z = (chartAt E a).symm (e.symm z + chartAt E a a) := rfl

@[simp] theorem mem_centeredChart_source : a ∈ (centeredChart e a).source :=
  mem_chart_source E a

@[simp] theorem centeredChart_self : centeredChart e a a = 0 := by
  simp [centeredChart_apply]

@[simp] theorem zero_mem_centeredChart_target : 0 ∈ (centeredChart e a).target :=
  centeredChart_self e a ▸ (centeredChart e a).map_source (mem_centeredChart_source e a)

theorem centeredChart_eq_zero {x : X} (hx : x ∈ (centeredChart e a).source) :
    centeredChart e a x = 0 ↔ x = a := by
  rw [← centeredChart_self e a]
  exact (centeredChart e a).injOn.eq_iff hx (mem_centeredChart_source e a)

theorem centeredChart_symm_eq {z : ℂ × ℂ} (hz : z ∈ (centeredChart e a).target) :
    (centeredChart e a).symm z = a ↔ z = 0 := by
  rw [← centeredChart_eq_zero e a ((centeredChart e a).map_target hz),
    (centeredChart e a).right_inv hz]

variable [IsManifold 𝓘(ℂ, E) ∞ X]

theorem contMDiffAt_centeredChart {x : X} (hx : x ∈ (centeredChart e a).source) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ × ℂ) ∞ (centeredChart e a) x := by
  have hc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E a) x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas a) hx
  exact (contMDiffAt_iff_contDiffAt.mpr e.contDiff.contDiffAt).comp x
    (hc.sub_const (chartAt E a a))

theorem contMDiffAt_centeredChart_symm {z : ℂ × ℂ} (hz : z ∈ (centeredChart e a).target) :
    ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ (centeredChart e a).symm z := by
  have hc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E a).symm
      (e.symm z + chartAt E a a) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas a) hz
  have hh : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ (fun p ↦ e.symm p + chartAt E a a) z :=
    contMDiffAt_iff_contDiffAt.mpr (e.symm.contDiff.contDiffAt.add contDiffAt_const)
  change ContMDiffAt _ _ _ ((chartAt E a).symm ∘ (fun p ↦ e.symm p + chartAt E a a)) z
  exact hc.comp z hh

theorem contMDiffAt_direction {x : X} (hx : x ∈ (centeredChart e a).source) (hne : x ≠ a) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (slope ∘ centeredChart e a) x :=
  (contMDiffAt_slope (mt (centeredChart_eq_zero e a hx).mp hne)).comp x
    (contMDiffAt_centeredChart e a hx)

end PointBlowup

end ComplexGeometry
