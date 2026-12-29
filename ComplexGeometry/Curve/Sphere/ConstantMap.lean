module

public import ComplexGeometry.Curve.Map.Genus
public import ComplexGeometry.Curve.Topology.CurveBetti
public import ComplexGeometry.Fibration.Curve.CurveSurjection

/-!
# Maps from the projective line to a curve with positive first Betti number
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [ConnectedSpace B] [CompactSpace B]

theorem eq_of_sphere_map_of_firstBettiNumber_pos (hb : 0 < firstBettiNumber B)
    {g : RiemannSphere → B} (hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g) (z w : RiemannSphere) :
    g z = g w := by
  by_contra h
  have hs := surjective_of_proper_nonconstant_to_curve hg hg.continuous.isProperMap ⟨z,w,h⟩
  have he : curveGenus RiemannSphere = 0 :=
    (curveGenus_eq_zero_iff_sphere RiemannSphere).mpr ⟨Diffeomorph.refl _ _ _⟩
  have hz := Nat.eq_zero_of_le_zero ((curveGenus_le_of_surjective hg hs).trans_eq he)
  simp [firstBettiNumber_eq_two_mul_curveGenus,hz] at hb

end ComplexGeometry
