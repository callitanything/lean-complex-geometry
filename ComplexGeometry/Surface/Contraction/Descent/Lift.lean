module

public import ComplexGeometry.Surface.Contraction.Model
import ComplexGeometry.Surface.Blowup.PointBlowupManifold
import ComplexGeometry.Surface.Contraction.Manifold
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Lifting the contraction to the blow-up of its center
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
def toBlowup (x : X) : PointBlowup e D.center where
  base := D.project x
  direction := if x ∈ D.localMap.target then (D.localMap.symm x).direction
    else slope (centeredChart e D.center (D.project x))
  outside := by
    intro hx
    split
    · next hm =>
      have hn : (D.localMap.symm x).base ≠ 0 := by
        rw [← D.coordinate_project]
        exact mt (D.coordinate_eq_zero ((D.rep_project_mem x).mpr hm)).mp hx
      rw [(D.localMap.symm x).outside hn,Function.comp_apply,Function.comp_apply,
        planeCenteredChart,D.centeredChart_apply,D.coordinate_project]
    · rfl

@[simp] theorem blowdown_toBlowup (x : X) : blowdown e D.center (D.toBlowup x) = D.project x := rfl

theorem direction_toBlowup {x : X} (hx : x ∈ D.localMap.target) :
    (D.toBlowup x).direction = (D.localMap.symm x).direction := by
  simp only [toBlowup,ite_eq_left hx]

theorem modelPoint_toBlowup {x : X} (hx : x ∈ D.localMap.target) :
    D.modelPoint (D.toBlowup x) = D.localMap.symm x :=
  PointReplacement.ext (D.coordinate_project x) (D.direction_toBlowup hx)

@[simp] theorem toBlowup_curve (z : RiemannSphere) :
    D.toBlowup (i z) = exceptional e D.center z := by
  apply PointReplacement.ext (D.project_curve z)
  rw [D.direction_toBlowup (D.target z),D.symm_curve]
  rfl

variable [IsManifold 𝓘(ℂ,E) ∞ X]

theorem holomorphic_toBlowup : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ D.toBlowup := by
  intro x
  rw [PointBlowup.contMDiffAt_iff]
  refine ⟨D.holomorphic x,?_⟩
  intro hx
  have hm : x ∈ D.localMap.target := D.project_mem.mp (D.centeredChart_source.le hx)
  have h₁ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ D.localMap.symm x :=
    D.localMap.symm.contMDiffOn.contMDiffAt (D.localMap.open_target.mem_nhds hm)
  have h₂ := contMDiffAt_direction_on e (0 : E) (p := D.localMap.symm x) (mem_univ _)
  apply (h₂.comp x h₁).congr_of_eventuallyEq
  filter_upwards [D.localMap.open_target.mem_nhds hm] with y hy
  exact D.direction_toBlowup hy

end Contraction

end ComplexGeometry
