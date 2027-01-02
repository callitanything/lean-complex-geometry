module

public import ComplexGeometry.Surface.Exceptional.Normal.RegularNormalFrame
public import ComplexGeometry.Surface.Exceptional.Coordinates.SphereGauge
import ComplexGeometry.Divisor.NormalBundle.NormalChart
import ComplexGeometry.Fibration.RegularFiber.FiberDifferential

/-!
# An affine tangent vector and its normal quotient
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace ExceptionalNeighborhood

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {i : RiemannSphere → X} {a x : RiemannSphere} {z : ℂ}
variable [FiniteDimensional ℂ E] {P : NormalProjection E i (hyperplane.power (-1))}

variable (E i a) in
def affineTangent (z : ℂ) : E := (alongScale a z)⁻¹ • tangent E i a ↑z

def affineProject (P : NormalProjection E i (hyperplane.power (-1))) (a : RiemannSphere) (z : ℂ) : E →L[ℂ] ℂ := (transverseScale a z)⁻¹ • normal P a ↑z

omit [FiniteDimensional ℂ E] in
theorem covector_smul_apply (c : ℂ) (L : E →L[ℂ] ℂ) (v : E) : (c • L) v = c • L v := rfl

namespace Frame

variable (F : Frame P a)

def affineAlong (z : ℂ) : E →L[ℂ] ℂ := alongScale a z • F.along ↑z

def affineLift (z : ℂ) : E := transverseScale a z • F.lift ↑z

variable {F}

namespace Good

variable (h : F.Good ↑z)

include h in
theorem affineAlong_tangent :
    F.affineAlong z (affineTangent E i a z) = 1 := by
  rw [affineAlong,affineTangent,covector_smul_apply,map_smul,
    smul_inv_smul₀ (nonzero_alongScale h.sphere),h.along_tangent]

include h in
theorem affineProject_lift :
    affineProject P a z (F.affineLift z) = 1 := by
  rw [affineProject,affineLift,covector_smul_apply,map_smul,
    inv_smul_smul₀ (nonzero_transverseScale h.sphere),h.normal_lift]

include h in
theorem affineProject_tangent :
    affineProject P a z (affineTangent E i a z) = 0 := by
  rw [affineProject,affineTangent,covector_smul_apply,map_smul,
    normal_tangent P h.sphere h.ambient,smul_zero,smul_zero]

include h in
theorem affineTangent_eq :
    affineTangent E i a z =
      preferredToChart h.ambient (modelDifferential ℂ E i ↑z 1) := by
  rw [affineTangent,tangent,chartDifferential_eq h.sphere h.ambient]
  change _ • preferredToChart h.ambient
    (modelDifferential ℂ E i ↑z ((preferredToChart h.sphere).symm 1)) = _
  rw [tangent_factor]
  have he : modelDifferential ℂ E i ↑z (alongScale a z) =
      alongScale a z • modelDifferential ℂ E i ↑z 1 := by
    rw [← map_smul,smul_eq_mul,mul_one]
  rw [he,map_smul,inv_smul_smul₀ (nonzero_alongScale h.sphere)]

include h in
theorem affineProject_eq (v : E) :
    affineProject P a z v = P.project ↑z ((preferredToChart h.ambient).symm v) := by
  rw [affineProject,covector_smul_apply]
  change _ • normalChart _ _ _ _ _ v = _
  rw [P.chart_eq h.ambient,LinearMap.smul_apply]
  change _ • ((hyperplane.power (-1)).factor (↑z : RiemannSphere) a ↑z • _) = _
  rw [normal_factor h.line,inv_smul_smul₀ (nonzero_transverseScale h.sphere)]
  rfl

include h in
theorem resolve {v : E} (hv : affineProject P a z v = 0) :
    F.affineAlong z v • affineTangent E i a z = v := by
  rw [h.affineProject_eq,← LinearMap.mem_ker,P.ker] at hv
  obtain ⟨w,hw⟩ := hv
  have he : v = w • affineTangent E i a z := by
    rw [h.affineTangent_eq,← map_smul,← map_smul,smul_eq_mul,mul_one,hw,
      LinearEquiv.apply_symm_apply]
  rw [he,map_smul,h.affineAlong_tangent,smul_eq_mul,mul_one]

end Good

end Frame

end ExceptionalNeighborhood

end ComplexGeometry
