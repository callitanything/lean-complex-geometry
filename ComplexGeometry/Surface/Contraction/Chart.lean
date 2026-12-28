module

public import ComplexGeometry.Surface.Contraction.Coordinates

/-!
# An open chart on the quotient surface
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

theorem param_coordinate {y : D.Space} (hy : D.rep y ∈ D.localMap.target) :
    D.param (D.coordinate y) = y := by
  rw [coordinate,D.param_base]
  change D.project (D.localMap (D.localMap.symm (D.rep y))) = y
  rw [show D.localMap (D.localMap.symm (D.rep y)) = D.rep y from D.localMap.right_inv hy,
    D.project_rep]

theorem coordinate_param {v : E} (hv : lift e (0 : E) v ∈ D.localMap.source) :
    D.coordinate (D.param v) = v := by
  rw [param,D.coordinate_project,show D.localMap.symm (D.localMap (lift e (0 : E) v)) =
    lift e (0 : E) v from D.localMap.left_inv hv]
  rfl

theorem coordinate_eq_zero {y : D.Space} (hy : D.rep y ∈ D.localMap.target) :
    D.coordinate y = 0 ↔ y = D.centre := by
  refine ⟨fun h ↦ ?_,fun h ↦ h ▸ D.coordinate_centre⟩
  rw [← D.param_coordinate hy,h,D.param_zero]

variable [T2Space X]

theorem continuousAt_coordinate {y : D.Space} (hy : D.rep y ∈ D.localMap.target) :
    ContinuousAt D.coordinate y := by
  refine continuousAt_through_closed_map D.proper.isClosedMap D.surjective ?_
  rintro x rfl
  rw [show D.coordinate ∘ D.project = blowdown e (0 : E) ∘ D.localMap.symm from
    funext D.coordinate_project]
  exact (continuous_blowdown e (0 : E)).continuousAt.comp
    (D.localMap.symm.contMDiffOn.continuousOn.continuousAt
      (D.localMap.open_target.mem_nhds ((D.rep_project_mem x).mp hy)))

omit [T2Space X] in
theorem continuousAt_param {v : E} (hv : lift e (0 : E) v ∈ D.localMap.source) :
    ContinuousAt D.param v := by
  refine continuousAt_through_closed_map (isProperMap_blowdown e (0 : E)).isClosedMap
    (surjective_blowdown e (0 : E)) ?_
  rintro p rfl
  rw [show D.param ∘ blowdown e (0 : E) = D.project ∘ D.localMap from funext D.param_base]
  exact D.continuous.continuousAt.comp
    (D.localMap.contMDiffOn.continuousOn.continuousAt
      (D.localMap.open_source.mem_nhds ((D.lift_base_mem p).mp hv)))

def centreChart : OpenPartialHomeomorph D.Space E where
  toFun := D.coordinate
  invFun := D.param
  source := D.rep ⁻¹' D.localMap.target
  target := lift e (0 : E) ⁻¹' D.localMap.source
  map_source' := fun _ h ↦ (D.lift_base_mem _).mpr (D.localMap.map_target h)
  map_target' := fun _ h ↦ (D.rep_project_mem _).mpr (D.localMap.map_source h)
  left_inv' := fun _ h ↦ D.param_coordinate h
  right_inv' := fun _ h ↦ D.coordinate_param h
  open_source := by
    rw [← (D.proper.isClosedMap.isQuotientMap D.continuous D.surjective).isCoinducing.isOpen_preimage]
    convert D.localMap.open_target using 1
    exact Set.ext D.rep_project_mem
  open_target := by
    rw [← ((isProperMap_blowdown e (0 : E)).isClosedMap.isQuotientMap
      (continuous_blowdown e (0 : E)) (surjective_blowdown e (0 : E))).isCoinducing.isOpen_preimage]
    convert D.localMap.open_source using 1
    exact Set.ext D.lift_base_mem
  continuousOn_toFun := fun _ h ↦ (D.continuousAt_coordinate h).continuousWithinAt
  continuousOn_invFun := fun _ h ↦ (D.continuousAt_param h).continuousWithinAt

theorem centre_mem : D.centre ∈ D.centreChart.source := D.target infinity

theorem project_mem {x : X} : D.project x ∈ D.centreChart.source ↔ x ∈ D.localMap.target :=
  D.rep_project_mem x

end Contraction

end ComplexGeometry
