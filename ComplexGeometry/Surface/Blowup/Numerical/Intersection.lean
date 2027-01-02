module

import ComplexGeometry.Surface.Intersection.Pairing.ModificationIntersection
import ComplexGeometry.Surface.Contraction.Canonical
import ComplexGeometry.Surface.Blowup.Transform.TangentDivisor
public import ComplexGeometry.Surface.Blowup.Canonical.ExceptionalCurve
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

/-!
# Intersection numbers of exceptional divisors and pulled back lines
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

open LineCocycle

namespace PointBlowup

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  {ι κ : Type*} (L : LineCocycle E X ι) (K : LineCocycle E X κ)

theorem intersectionNumber_pullback :
    (L.pullback (contMDiff_blowdown e a)).intersectionNumber (finrank_eq_two e)
      (K.pullback (contMDiff_blowdown e a)) = L.intersectionNumber (finrank_eq_two e) K :=
  (isModificationOffFinite e a).intersectionNumber_pullback (finrank_eq_two e) L K

theorem intersectionNumber_exceptional (L' : LineCocycle E (PointBlowup e a) ι) :
    L'.intersectionNumber (finrank_eq_two e) (exceptionalLine e a) =
      L'.degreeOnCurve (contMDiff_exceptional e a) :=
  intersectionNumber_eq_degreeOnCurve (finrank_eq_two e) L' (contMDiff_exceptional e a)
    (isClosedEmbedding_exceptional e a).isEmbedding (injective_mfderiv_exceptional e a)
    (isDefiningSection_exceptional e a)

theorem intersectionNumber_pullback_exceptional :
    (L.pullback (contMDiff_blowdown e a)).intersectionNumber
      (finrank_eq_two e) (exceptionalLine e a) = 0 :=
  (intersectionNumber_exceptional e a _).trans (degreeOnCurve_pullback e a L)

theorem intersectionNumber_exceptional_pullback :
    (exceptionalLine e a).intersectionNumber (finrank_eq_two e)
      (L.pullback (contMDiff_blowdown e a)) = 0 :=
  (intersectionNumber_comm _ _ _).trans (intersectionNumber_pullback_exceptional e a L)

theorem intersectionNumber_exceptional_self :
    (exceptionalLine e a).intersectionNumber (finrank_eq_two e) (exceptionalLine e a) = -1 :=
  (intersectionNumber_exceptional e a _).trans (exceptionalLine_degree e a)

theorem intersectionNumber_canonical_exceptional :
    (canonicalLine E (PointBlowup e a)).intersectionNumber (finrank_eq_two e)
      (exceptionalLine e a) = -1 :=
  (intersectionNumber_exceptional e a _).trans
    ((canonical_degree_eq_selfIntersection e a).trans (selfIntersection e a))

end PointBlowup

end ComplexGeometry
