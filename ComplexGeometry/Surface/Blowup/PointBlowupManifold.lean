module

import ComplexGeometry.Surface.Blowup.PointBlowupTransition
public import ComplexGeometry.Surface.Blowup.PointBlowupAtlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The holomorphic blow-up and its projection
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
variable [T1Space X] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem contDiffOn_transition (i j : X ⊕ Bool) :
    ContDiffOn ℂ ∞ ((patch e a i).symm.trans (patch e a j))
      ((patch e a i).symm.trans (patch e a j)).source := by
  intro z hz
  have h := contMDiffAt_patch_comp e a (f := (patch e a i).symm) (j := j) (y := z)
    hz.2 (contMDiffAt_base_patch e a hz.1) (contMDiffAt_direction_patch e a hz.1)
  exact (contMDiffAt_iff_contDiffAt.mp h).contDiffWithinAt

instance : IsManifold 𝓘(ℂ, E) ∞ (PointBlowup e a) := by
  apply isManifold_of_contDiffOn 𝓘(ℂ, E) ∞ (PointBlowup e a)
  intro u v hu hv
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨j, rfl⟩ := hv
  simpa using contDiffOn_transition e a i j

omit [T1Space X] in
theorem contMDiff_blowdown : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (blowdown e a) := by
  let : T1Space X := ChartedSpace.t1Space E X
  intro p
  rw [contMDiffAt_iff_source]
  exact (contMDiffAt_base_patch e a (j := patchIndex e a p)
    ((chartAt E p).map_source (mem_chart_source E p))).contMDiffWithinAt

omit [T1Space X] in
theorem contMDiffAt_direction_on {p : PointBlowup e a} (hp : p.base ∈ (centeredChart e a).source) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ PointReplacement.direction p := by
  let : T1Space X := ChartedSpace.t1Space E X
  rw [contMDiffAt_iff_source]
  have hh : ((chartAt E p).symm (chartAt E p p)).base ∈ (centeredChart e a).source := by
    rwa [(chartAt E p).left_inv (mem_chart_source E p)]
  exact (contMDiffAt_direction_patch e a (j := patchIndex e a p)
    ((chartAt E p).map_source (mem_chart_source E p)) hh).contMDiffWithinAt

variable {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] {f : Y → PointBlowup e a} {y : Y}

theorem contMDiffAt_iff :
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f y ↔
      ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (blowdown e a ∘ f) y ∧
      ((f y).base ∈ (centeredChart e a).source →
        ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ (PointReplacement.direction ∘ f) y) := by
  constructor
  · exact fun hf ↦ ⟨(contMDiff_blowdown e a (f y)).comp y hf,
      fun h ↦ (contMDiffAt_direction_on e a h).comp y hf⟩
  · rintro ⟨hb, hd⟩
    rw [contMDiffAt_iff_target]
    exact ⟨PointReplacement.continuousAt_of_base (centeredChart e a).open_source hb.continuousAt
      (fun h ↦ (hd h).continuousAt), contMDiffAt_patch_comp e a (j := patchIndex e a (f y))
        (mem_patch e a (f y)) hb hd⟩

theorem contMDiff_exceptional : ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) ∞ (exceptional e a) :=
  fun _ ↦ (contMDiffAt_iff e a).mpr ⟨contMDiffAt_const, fun _ ↦ contMDiffAt_id⟩

theorem contMDiffAt_lift {x : X} (hx : x ≠ a) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (lift e a) x :=
  (contMDiffAt_iff e a).mpr ⟨contMDiffAt_id, fun hu ↦ contMDiffAt_direction e a hu hx⟩

end PointBlowup

end ComplexGeometry
