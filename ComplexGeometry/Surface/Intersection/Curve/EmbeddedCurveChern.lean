module

import ComplexGeometry.Divisor.Hypersurface.Chern
public import ComplexGeometry.Surface.Exceptional.RationalIntersection
public import ComplexGeometry.LineBundle.Chern.RationalChern
import ComplexGeometry.Curve.Sphere.LineBundle.Picard
import ComplexGeometry.LineBundle.Log.Period.RationalPullback
import ComplexGeometry.LineBundle.Picard.Chern
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Surface.MinimalModel.MinimalSurface

/-!
# Embedded curves and the vanishing of the ambient canonical class

In a surface with rationally trivial canonical class every smooth
rational curve has square minus two. A vanishing second Betti number
excludes smooth rational curves altogether.
-/

public section

open Function Module Set
open scoped ContDiff Manifold

namespace ComplexGeometry

open RiemannSphere
open scoped ComplexGeometry.RiemannSphere

variable {E F : Type*} {M X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [T2Space M] [ParacompactSpace M]

namespace LineCocycle

variable {ι : Type*} (L : LineCocycle E M ι) {i : RiemannSphere → M}
  (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)

theorem degreeOnCurve_sphere_of_rationalFirstChern_eq_zero (hc : L.rationalFirstChern = 0) :
    L.degreeOnCurve hi = 0 := by
  have hz := L.firstChern_pullback_sphere_of_rationalFirstChern_eq_zero hi hc
  obtain ⟨d⟩ := (picardClass_eq_iff _ (hyperplane.power (L.pullback hi).degree)).mp
    ((picardClass_eq_pow_degree _).trans (hyperplane.picardClass_power _).symm)
  rw [d.firstChern_eq,firstChern_power,hyperplane_firstChern_zsmul_eq_zero_iff] at hz
  exact hz

theorem isTrivial_pullback_sphere_of_rationalFirstChern_eq_zero (hc : L.rationalFirstChern = 0) :
    (L.pullback hi).IsTrivial :=
  (isTrivial_iff_degree_eq_zero _).mpr (L.degreeOnCurve_sphere_of_rationalFirstChern_eq_zero hi hc)

theorem isTrivial_pullback_sphere_of_bettiNumber_eq_zero (hb : bettiNumber M 2 = 0) :
    (L.pullback hi).IsTrivial :=
  L.isTrivial_pullback_sphere_of_rationalFirstChern_eq_zero hi
    (L.rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb)

end LineCocycle

variable [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E] {i : RiemannSphere → M}

theorem IsEmbeddedRationalCurve.selfIntersection_eq_neg_two (C : IsEmbeddedRationalCurve E i)
    (hd : finrank ℂ E = 2) (hc : (canonicalLine E M).rationalFirstChern = 0) :
    C.selfIntersection hd = -2 :=
  C.normalDegree_eq_neg_two hd hc (C.hasNormalDegree_selfIntersection hd)

theorem IsEmbeddedRationalCurve.secondBettiNumber_pos (C : IsEmbeddedRationalCurve E i)
    (hd : finrank ℂ E = 2) : 0 < bettiNumber M 2 := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,hd])
  refine pos_of_ne_zero fun hb ↦ canonical_rationalFirstChern_ne_zero ?_
  exact hypersurface_rationalFirstChern_of_bettiNumber_eq_zero e C.holomorphic C.immersion
    (C.holomorphic.continuous.isClosedEmbedding C.embedding.injective) hb

theorem not_isEmbeddedRationalCurve_of_bettiNumber_eq_zero (hd : finrank ℂ E = 2)
    (hb : bettiNumber M 2 = 0) (i : RiemannSphere → M) : ¬ IsEmbeddedRationalCurve E i :=
  fun C ↦ (C.secondBettiNumber_pos hd).ne' hb

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ,F) ∞ X]

/-- Every closed smooth surface in a complex threefold with vanishing
second Betti number is minimal, even without a fibration. -/
theorem hypersurface_isMinimal_of_bettiNumber_eq_zero (e : E ≃ₗ[ℂ] F × ℂ) {j : X → M}
    (hj : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ j) (hemb : Topology.IsClosedEmbedding j)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) j x))
    (hd : finrank ℂ F = 2) (hb : bettiNumber M 2 = 0) : IsMinimalSurface F X := by
  let := hemb.isEmbedding.t2Space
  let := hemb.paracompactSpace
  exact isMinimalSurface_of_rationalFirstChern_eq_zero hd
    (hypersurface_rationalFirstChern_of_bettiNumber_eq_zero e hj hinj hemb hb)

end ComplexGeometry
