module

public import ComplexGeometry.Surface.Blowup.Transform.StrictSequence
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Blowup.Numerical.AdjunctionTransform
import ComplexGeometry.Surface.Blowup.Transform.TransformIntersection
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# The projection formula for the class of a strict transform
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle PointBlowup Module
universe u

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {ι κ : Type u} {L : LineCocycle E X ι} {K : LineCocycle E Y κ}
  {s : L.sections} {t : K.sections} {m : List ℕ} {p : Y → X}

namespace IsStrictTransformSequence

theorem compact [CompactSpace X] (h : IsStrictTransformSequence s t m p) :
    CompactSpace Y :=
  ⟨by simpa using h.isBlowdownSequence.proper.isCompact_preimage isCompact_univ⟩

variable [cx : CompactSpace X] [cy : CompactSpace Y]

theorem intersectionNumber_pullback (h : IsStrictTransformSequence s t m p)
    (d : finrank ℂ E = 2) {ν : Type*} (A : LineCocycle E X ν) :
    (A.pullback h.isBlowdownSequence.holomorphic).intersectionNumber d K =
      A.intersectionNumber d L := by
  induction h generalizing cx cy ν with
  | refl => rw [pullback_id]
  | cons e a ha k ih =>
    exact (ih (A.pullback (contMDiff_blowdown e a))).trans
      (intersectionNumber_pullback_transformLine e a _ _ _)

theorem selfIntersection_eq (h : IsStrictTransformSequence s t m p)
    (d : finrank ℂ E = 2) :
    L.intersectionNumber d L =
      K.intersectionNumber d K + (m.map (fun (i : ℕ) ↦ (i : ℤ)^2)).sum := by
  induction h generalizing cx cy with
  | refl => simp
  | cons e a ha k ih =>
    rw [List.map_cons,List.sum_cons,sq,add_left_comm,← ih]
    rw [intersectionNumber_strictTransformLine,add_sub_cancel]

theorem canonicalIntersection_eq (h : IsStrictTransformSequence s t m p)
    (d : finrank ℂ E = 2) :
    (canonicalLine E Y).intersectionNumber d K =
      (canonicalLine E X).intersectionNumber d L + (m.sum : ℤ) := by
  induction h generalizing cx cy with
  | refl => simp
  | cons e a ha k ih =>
    rw [ih,intersectionNumber_canonical_transformLine,List.sum_cons,Nat.cast_add,add_assoc]



end IsStrictTransformSequence

end ComplexGeometry
