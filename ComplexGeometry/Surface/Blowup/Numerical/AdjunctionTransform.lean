module

import ComplexGeometry.Surface.Blowup.Transform.TransformIntersection
import ComplexGeometry.Surface.Adjunction.AdjunctionGenus
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Surface.Blowup.Transform.StrictTransform
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

/-!
# Adjunction for a smooth divisor and the change of its numerical terms under blow-up
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

section

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] {ι : Type*} {L : LineCocycle E X ι}
  {s : L.sections}

theorem LineCocycle.IsDefiningSection.adjunction_genus (h : finrank ℂ E = 2)
    {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
    [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] {i : B → X}
    (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (he : Topology.IsEmbedding i)
    (hd : ∀ b, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b))
    (hs : IsDefiningSection s (range i)) :
    (canonicalLine E X).intersectionNumber h L + L.intersectionNumber h L =
      2 * (curveGenus B : ℤ) - 2 := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,h])
  have hD := hs.isSmoothHypersurface e
  rw [intersectionNumber_eq_degreeOnCurve h _ hi he hd hs,
    intersectionNumber_eq_degreeOnCurve h _ hi he hd hs,
    ← hD.intersectionWith_eq hi hs]
  exact hD.adjunction_genus hi hd

end

open RiemannSphere
open scoped RiemannSphere

open LineCocycle

namespace PointBlowup

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  (s : L.sections) (t : K.sections)

theorem intersectionNumber_strictTransformLine :
    (strictTransformLine e a s).intersectionNumber (finrank_eq_two e) (strictTransformLine e a t) =
      L.intersectionNumber (finrank_eq_two e) K -
        (L.multiplicityAt s a).toNat * ((K.multiplicityAt t a).toNat : ℤ) :=
  intersectionNumber_transformLine e a L K _ _

theorem adjunction_transformLine (L : LineCocycle E X ι) (m : ℕ) :
    (canonicalLine E (PointBlowup e a)).intersectionNumber (finrank_eq_two e) (transformLine e a L m) +
        (transformLine e a L m).intersectionNumber (finrank_eq_two e) (transformLine e a L m) =
      (canonicalLine E X).intersectionNumber (finrank_eq_two e) L +
        L.intersectionNumber (finrank_eq_two e) L - m * ((m : ℤ) - 1) := by
  rw [intersectionNumber_canonical_transformLine,intersectionNumber_transformLine]
  ring

theorem adjunction_strictTransformLine :
    (canonicalLine E (PointBlowup e a)).intersectionNumber (finrank_eq_two e)
        (strictTransformLine e a s) +
      (strictTransformLine e a s).intersectionNumber (finrank_eq_two e) (strictTransformLine e a s) =
      (canonicalLine E X).intersectionNumber (finrank_eq_two e) L +
        L.intersectionNumber (finrank_eq_two e) L -
        (L.multiplicityAt s a).toNat * (((L.multiplicityAt s a).toNat : ℤ) - 1) :=
  adjunction_transformLine e a L _

end PointBlowup

end ComplexGeometry
