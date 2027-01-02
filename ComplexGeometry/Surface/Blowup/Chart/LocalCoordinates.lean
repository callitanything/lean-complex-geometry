module

import ComplexGeometry.Surface.Blowup.PointBlowupManifold
public import ComplexGeometry.Surface.Blowup.PointBlowupAtlas
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The affine blow-up charts as local biholomorphisms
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
  [T1Space X] [IsManifold 𝓘(ℂ,E) ∞ X]

variable (c : Bool)

omit [T1Space X] in
theorem contMDiffAt_coord {p : PointBlowup e a} (hp : p ∈ (coord e a c).source) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (coord e a c) p := by
  have hx := (contMDiffAt_centeredChart e a hp.1).comp p (contMDiff_blowdown e a p)
  have hy := (contMDiffAt_angle hp.2).comp p (contMDiffAt_direction_on e a hp.1)
  exact ((contMDiffAt_iff_contDiffAt.mpr (contDiff_axis c).contDiffAt).comp p hx).prodMk_space hy

theorem contMDiffAt_coord_symm {z : ℂ × ℂ} (hz : z ∈ (coord e a c).target) :
    ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ (coord e a c).symm z := by
  refine (contMDiffAt_iff e a).mpr ⟨?_,fun _ ↦ ?_⟩
  · exact ((contMDiffAt_centeredChart_symm e a (z := model c z) hz).comp z
      (contMDiffAt_iff_contDiffAt.mpr (contDiff_model c).contDiffAt)).congr_of_eventuallyEq
        (Eventually.of_forall (base_coord_symm e a c))
  · apply ((contMDiffAt_angle_symm c z.2).comp z
      (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)).congr_of_eventuallyEq
    filter_upwards [(coord e a c).open_target.mem_nhds hz] with w hw
    exact direction_coordInv e a hw

def localCoordinates :
    PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) (PointBlowup e a) (ℂ × ℂ) ∞ where
  toPartialEquiv := (coord e a c).toPartialEquiv
  open_source := (coord e a c).open_source
  open_target := (coord e a c).open_target
  contMDiffOn_toFun := fun _ hp ↦ (contMDiffAt_coord e a c hp).contMDiffWithinAt
  contMDiffOn_invFun := fun _ hz ↦ (contMDiffAt_coord_symm e a c hz).contMDiffWithinAt

end PointBlowup

end ComplexGeometry
