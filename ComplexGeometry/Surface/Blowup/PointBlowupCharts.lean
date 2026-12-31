module

public import ComplexGeometry.Surface.Blowup.PointBlowupMaps

/-!
# The two coordinate neighborhoods of the exceptional curve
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

variable (c : Bool)

theorem isOpen_coordSource : IsOpen (coordSource e a c) :=
  TopologicalSpace.isOpen_generateFrom_of_mem
    (Or.inr ⟨_,(angle c).open_source,rfl⟩)

theorem isOpen_coordTarget : IsOpen (coordTarget e a c) :=
  (centeredChart e a).open_target.preimage (contDiff_model c).continuous

theorem continuousAt_coordMap {p : PointBlowup e a} (hp : p ∈ coordSource e a c) :
    ContinuousAt (coordMap e a c) p := by
  have hb := ((centeredChart e a).continuousAt hp.1).comp
    (continuous_blowdown e a).continuousAt
  have hd := ((angle c).continuousAt hp.2).comp
    (PointReplacement.continuousAt_direction (p := p) hp.1)
  exact ((contDiff_axis c).continuous.continuousAt.comp hb).prodMk_nhds hd

theorem continuousAt_coordInv {z : ℂ × ℂ} (hz : z ∈ coordTarget e a c) :
    ContinuousAt (coordInv e a c) z := by
  apply PointReplacement.continuousAt_of_base (centeredChart e a).open_source
  · exact (((centeredChart e a).symm.continuousAt hz).comp
      (contDiff_model c).continuous.continuousAt).congr
      (Eventually.of_forall fun w ↦ (base_coordInv e a c w).symm)
  · intro _
    apply ((contMDiffAt_angle_symm c z.2).continuousAt.comp continuous_snd.continuousAt).congr
    exact ((isOpen_coordTarget e a c).eventually_mem hz).mono fun _ hu ↦
      (direction_coordInv e a hu).symm

/-- Coordinates near the exceptional divisor. The first coordinate cuts it out. -/
def coord : OpenPartialHomeomorph (PointBlowup e a) (ℂ × ℂ) where
  toFun := coordMap e a c
  invFun := coordInv e a c
  source := coordSource e a c
  target := coordTarget e a c
  map_source' := fun _ ↦ coordMap_mem e a
  map_target' := fun _ ↦ coordInv_mem e a
  left_inv' := fun _ ↦ coordInv_coordMap e a
  right_inv' := fun _ ↦ coordMap_coordInv e a
  open_source := isOpen_coordSource e a c
  open_target := isOpen_coordTarget e a c
  continuousOn_toFun := fun _ h ↦ (continuousAt_coordMap e a c h).continuousWithinAt
  continuousOn_invFun := fun _ h ↦ (continuousAt_coordInv e a c h).continuousWithinAt

theorem base_coord_symm (z : ℂ × ℂ) :
    ((coord e a c).symm z).base = (centeredChart e a).symm (model c z) :=
  base_coordInv e a c z

theorem coord_symm_eq_center {z : ℂ × ℂ} (hz : z ∈ (coord e a c).target) :
    ((coord e a c).symm z).base = a ↔ z.1 = 0 := by
  rw [base_coord_symm, centeredChart_symm_eq e a hz, model_eq_zero]

end PointBlowup

end ComplexGeometry
