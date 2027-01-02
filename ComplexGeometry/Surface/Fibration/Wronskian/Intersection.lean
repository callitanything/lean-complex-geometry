module

public import ComplexGeometry.Surface.Fibration.Wronskian.Coordinates
import ComplexGeometry.Surface.Fibration.Intersection.BaseDegree
import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Curve.RiemannRoch.Basic

/-!
# Intersection with the line of relative Wronskians
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [ConnectedSpace B] [CompactSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (b : B)
variable (d : finrank ℂ E = 2)

include b in
theorem intersectionNumber_wronskianLine {ι μ : Type*}
    (L : LineCocycle E X ι) (A : LineCocycle E X μ) :
    A.intersectionNumber d (L.wronskianLine hp) =
      A.intersectionNumber d (canonicalLine E X) + 2 * A.intersectionNumber d L -
      (2 * (curveGenus B : ℤ) - 2) * A.intersectionNumber d ((line (point b)).pullback hp) := by
  rw [wronskianLine,intersectionNumber_homLine_right,intersectionNumber_tensor_right,
    intersectionNumber_power_right,intersectionNumber_comm d A ((canonicalLine ℂ B).pullback hp),
    intersectionNumber_pullback_of_degree hp b,degree_canonicalLine,intersectionNumber_comm d A
      ((line (point b)).pullback hp)]

theorem canonical_intersection_wronskian_add_fiber (m : ℤ) :
    let K := canonicalLine E X
    let F := (line (point b)).pullback hp
    K.intersectionNumber d ((F.tensor (K.power m)).wronskianLine hp) =
      (2 * m + 1) * canonicalSquare X d + (4 - 2 * (curveGenus B : ℤ)) *
        K.intersectionNumber d F := by
  dsimp only
  rw [intersectionNumber_wronskianLine hp b,intersectionNumber_tensor_right,
    intersectionNumber_power_right,canonicalSquare]
  ring

end ComplexGeometry.LineCocycle
