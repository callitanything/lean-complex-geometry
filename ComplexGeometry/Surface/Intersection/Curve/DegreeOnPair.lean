module

import ComplexGeometry.Surface.Intersection.Curve.EffectiveCycle
public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection
import ComplexGeometry.Divisor.Component.FixedComponents
import ComplexGeometry.Divisor.Component.NegativeRestriction

/-!
# Nonnegative restriction degree on a pair of curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {i j : B → X} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j)
  (C : IsSmoothHypersurface ℂ E (range i)) (D : IsSmoothHypersurface ℂ E (range j))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}

include C in
theorem degreeOnCurve_nonneg_of_intersectionWith_nonneg
    (h : 0 ≤ C.intersectionWith hi) (hs : s ≠ 0) : 0 ≤ L.degreeOnCurve hi := by
  simpa using weighted_degreeOnCurve_nonneg (B := fun _ : Unit ↦ B) (i := fun _ ↦ i)
    (fun _ ↦ hi) (fun _ ↦ C) (fun _ ↦ 1) (fun _ ↦ by simpa using h) hs

include C D in
theorem degreeOnCurve_add_nonneg
    (hC : 0 ≤ C.intersectionWith hi + C.intersectionWith hj)
    (hD : 0 ≤ D.intersectionWith hi + D.intersectionWith hj)
    (hs : s ≠ 0) : 0 ≤ L.degreeOnCurve hi + L.degreeOnCurve hj := by
  let f : Bool → B → X := fun b ↦ if b then i else j
  have hf (b : Bool) : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ (f b) := by
    cases b
    · exact hj
    · exact hi
  have A (b : Bool) : IsSmoothHypersurface ℂ E (range (f b)) := by
    cases b
    · exact D
    · exact C
  have h (a : Bool) : 0 ≤ ∑ b, ((1 : ℕ) : ℤ) * (A a).intersectionWith (hf b) := by
    simp only [Fintype.sum_bool,Nat.cast_one,one_mul]
    cases a
    · exact hD
    · exact hC
  have ht := weighted_degreeOnCurve_nonneg (B := fun _ ↦ B) (i := f) hf A (fun _ ↦ 1) h hs
  simp only [Fintype.sum_bool,Nat.cast_one,one_mul] at ht
  exact ht

end LineCocycle

end ComplexGeometry
