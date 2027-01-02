module

import ComplexGeometry.Surface.Blowup.Numerical.DualPair
import ComplexGeometry.Surface.Blowup.Numerical.Anticanonical
import ComplexGeometry.LineBundle.Cohomology.SerreEuler
public import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference
public import ComplexGeometry.Surface.Blowup.Canonical.Modification
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import ComplexGeometry.LineBundle.Twist.Basic

/-! # Orthogonal pairs without auxiliary Serre-duality assumptions -/

@[expose] public noncomputable section

open Module IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry.PointBlowup

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  {ι : Type*} (L : LineCocycle E X ι)

include e in
private theorem canonical_euler :
    (canonicalLine E X).holomorphicEulerChar = structureEulerChar E X := by
  have h := canonical_holomorphicEulerChar (E := E) (X := X)
  rw [finrank_eq_two e] at h
  simpa using h

include e in
private theorem dual_euler :
    (L.homLine (canonicalLine E X)).holomorphicEulerChar = L.holomorphicEulerChar := by
  have h := L.holomorphicEulerChar_homLine_canonical
  rw [finrank_eq_two e] at h
  simpa using h

/-- The Riemann–Roch defect is an orthogonal-pair defect on a blowup. -/
theorem exists_orthogonal_pair_difference_serre :
    ∃ A B : LineCocycle E (PointBlowup e a) (PointBlowup e a),
      A.intersectionNumber (finrank_eq_two e) B = 0 ∧
        L.riemannRochDifference (finrank_eq_two e) =
          A.holomorphicEulerChar + B.holomorphicEulerChar -
          (A.tensor B).holomorphicEulerChar - structureEulerChar E (PointBlowup e a) :=
  exists_orthogonal_pair_difference e a L (canonical_euler e) (dual_euler e L)

/-- Orthogonal-pair additivity implies the surface Riemann–Roch formula. -/
theorem surfaceRiemannRoch_of_orthogonal_pairs_serre
    (h : ∀ A B : LineCocycle E (PointBlowup e a) (PointBlowup e a),
      A.intersectionNumber (finrank_eq_two e) B = 0 →
      (A.tensor B).holomorphicEulerChar + structureEulerChar E (PointBlowup e a) =
        A.holomorphicEulerChar + B.holomorphicEulerChar) :
    2 * (L.holomorphicEulerChar - structureEulerChar E X) =
      L.intersectionNumber (finrank_eq_two e) L -
        (canonicalLine E X).intersectionNumber (finrank_eq_two e) L :=
  surfaceRiemannRoch_of_orthogonal_pairs e a L (canonical_euler e) (dual_euler e L) h

/-- The anticanonical defect is an orthogonal-pair defect. -/
theorem exists_orthogonal_anticanonical_pair_serre :
    ∃ A B : LineCocycle E (PointBlowup e a) (PointBlowup e a),
      A.intersectionNumber (finrank_eq_two e) B = 0 ∧
        ((canonicalLine E X).power (-1 : ℤ)).holomorphicEulerChar -
            structureEulerChar E X - canonicalSquare X (finrank_eq_two e) =
          A.holomorphicEulerChar + B.holomorphicEulerChar -
          (A.tensor B).holomorphicEulerChar - structureEulerChar E (PointBlowup e a) :=
  exists_orthogonal_anticanonical_pair e a (canonical_euler e)

end ComplexGeometry.PointBlowup
