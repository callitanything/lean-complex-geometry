module

public import ComplexGeometry.Surface.Blowup.Basic
public import ComplexGeometry.Surface.Blowup.PointIncidence

/-!
# The local parametrizations over the center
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

def coordSource : Set (PointBlowup e a) :=
  {p | p.base ∈ (centeredChart e a).source ∧ p.direction ∈ (angle c).source}

def coordTarget : Set (ℂ × ℂ) := model c ⁻¹' (centeredChart e a).target

def coordMap (p : PointBlowup e a) : ℂ × ℂ :=
  (axis c (centeredChart e a p.base), angle c p.direction)

def coordInv (z : ℂ × ℂ) : PointBlowup e a :=
  if z.1 = 0 then exceptional e a ((angle c).symm z.2)
  else lift e a ((centeredChart e a).symm (model c z))

theorem base_coordInv (z : ℂ × ℂ) :
    (coordInv e a c z).base = (centeredChart e a).symm (model c z) := by
  unfold coordInv
  split
  next h =>
    rw [(model_eq_zero c z).mpr h]
    exact ((centeredChart_symm_eq e a (zero_mem_centeredChart_target e a)).mpr rfl).symm
  · rfl

variable {c}

theorem direction_coordInv {z : ℂ × ℂ} (hz : z ∈ coordTarget e a c) :
    (coordInv e a c z).direction = (angle c).symm z.2 := by
  unfold coordInv
  split
  · rfl
  next h =>
    change slope (centeredChart e a ((centeredChart e a).symm (model c z))) = _
    rw [(centeredChart e a).right_inv hz, slope_model c h]

theorem model_coordMap {p : PointBlowup e a} (hp : p ∈ coordSource e a c) :
    model c (coordMap e a c p) = centeredChart e a p.base :=
  model_axis hp.2 fun h ↦ p.outside (mt (centeredChart_eq_zero e a hp.1).mpr h)

theorem coordMap_mem {p : PointBlowup e a} (hp : p ∈ coordSource e a c) :
    coordMap e a c p ∈ coordTarget e a c := by
  change model c _ ∈ (centeredChart e a).target
  rw [model_coordMap e a hp]
  exact (centeredChart e a).map_source hp.1

theorem coordInv_mem {z : ℂ × ℂ} (hz : z ∈ coordTarget e a c) :
    coordInv e a c z ∈ coordSource e a c := by
  constructor
  · rw [base_coordInv]
    exact (centeredChart e a).map_target hz
  · rw [direction_coordInv e a hz]
    exact (angle c).map_target (by simp only [angle_target, mem_univ])

theorem coordInv_coordMap {p : PointBlowup e a} (hp : p ∈ coordSource e a c) :
    coordInv e a c (coordMap e a c p) = p := by
  apply PointReplacement.ext
  · rw [base_coordInv, model_coordMap e a hp, (centeredChart e a).left_inv hp.1]
  · rw [direction_coordInv e a (coordMap_mem e a hp)]
    exact (angle c).left_inv hp.2

theorem coordMap_coordInv {z : ℂ × ℂ} (hz : z ∈ coordTarget e a c) :
    coordMap e a c (coordInv e a c z) = z := by
  unfold coordMap
  rw [base_coordInv, (centeredChart e a).right_inv hz, axis_model, direction_coordInv e a hz,
    (angle c).right_inv (by simp only [angle_target, mem_univ])]

end PointBlowup

end ComplexGeometry
