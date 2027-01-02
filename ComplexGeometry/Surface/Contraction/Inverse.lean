module

public import ComplexGeometry.Surface.Contraction.Descent.Lift
import ComplexGeometry.Surface.Blowup.PointBlowupManifold
import ComplexGeometry.Surface.Contraction.Manifold
import ComplexGeometry.Surface.Contraction.Outside
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# An explicit inverse to the lifted contraction
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

namespace Contraction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {i : RiemannSphere → X}
  {e : E ≃L[ℂ] ℂ × ℂ}
variable (D : Contraction e i)

variable [T2Space X]

open scoped Classical in
def fromBlowup (p : PointBlowup e D.center) : X :=
  if p.base ∈ D.centerChart.source then D.localMap (D.modelPoint p) else D.rep p.base

theorem fromBlowup_chart {p : PointBlowup e D.center} (hp : p.base ∈ D.centerChart.source) :
    D.fromBlowup p = D.localMap (D.modelPoint p) := by
  rw [fromBlowup,ite_eq_left hp]

@[simp] theorem project_fromBlowup (p : PointBlowup e D.center) :
    D.project (D.fromBlowup p) = p.base := by
  unfold fromBlowup
  split
  · exact D.project_modelPoint (by assumption)
  · exact D.project_rep _

theorem fromBlowup_off {p : PointBlowup e D.center} (hp : p.base ≠ D.center) :
    D.fromBlowup p = D.rep p.base := by
  have h : D.fromBlowup p ∉ range i := by rw [← D.project_eq_center,D.project_fromBlowup]; exact hp
  exact (D.rep_project h).symm.trans (congrArg D.rep (D.project_fromBlowup p))

@[simp] theorem fromBlowup_toBlowup (x : X) : D.fromBlowup (D.toBlowup x) = x := by
  by_cases hx : x ∈ D.localMap.target
  · rw [D.fromBlowup_chart (D.project_mem.mpr hx),D.modelPoint_toBlowup hx]
    exact D.localMap.right_inv hx
  · have hn : x ∉ range i := by
      rintro ⟨z,rfl⟩
      exact hx (D.target z)
    rw [D.fromBlowup_off (mt D.project_eq_center.mp hn)]
    exact D.rep_project hn

@[simp] theorem toBlowup_fromBlowup (p : PointBlowup e D.center) :
    D.toBlowup (D.fromBlowup p) = p := by
  apply PointReplacement.ext (D.project_fromBlowup p)
  by_cases hp : p.base ∈ D.centerChart.source
  · have hs := D.modelPoint_mem hp
    rw [D.fromBlowup_chart hp,D.direction_toBlowup (D.localMap.map_source hs),
      show D.localMap.symm (D.localMap (D.modelPoint p)) = D.modelPoint p from
        D.localMap.left_inv hs]
    rfl
  · have hn : p.base ≠ D.center := fun h ↦ hp (h.symm ▸ D.center_mem)
    have hn' : (D.toBlowup (D.fromBlowup p)).base ≠ D.center :=
      (D.project_fromBlowup p).trans_ne hn
    rw [(D.toBlowup (D.fromBlowup p)).outside hn',p.outside hn]
    exact congrArg _ (D.project_fromBlowup p)

variable [IsManifold 𝓘(ℂ,E) ∞ X]

theorem holomorphic_fromBlowup : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ D.fromBlowup := by
  intro p
  have hb := continuous_blowdown e D.center
  by_cases hp : p.base ∈ D.centerChart.source
  · have hs := D.modelPoint_mem hp
    have h₁ := D.localMap.contMDiffOn.contMDiffAt (D.localMap.open_source.mem_nhds hs)
    apply (h₁.comp p (D.contMDiffAt_modelPoint hp)).congr_of_eventuallyEq
    filter_upwards [hb.continuousAt.preimage_mem_nhds
      (D.centerChart.open_source.mem_nhds hp)] with q hq
    exact D.fromBlowup_chart hq
  · have hn : p.base ≠ D.center := fun h ↦ hp (h.symm ▸ D.center_mem)
    apply ((D.contMDiffAt_rep hn).comp p (contMDiff_blowdown e D.center p)).congr_of_eventuallyEq
    filter_upwards [hb.continuousAt.preimage_mem_nhds
      (isClosed_singleton.isOpen_compl.mem_nhds hn)] with q hq
    exact D.fromBlowup_off hq

end Contraction

end ComplexGeometry
