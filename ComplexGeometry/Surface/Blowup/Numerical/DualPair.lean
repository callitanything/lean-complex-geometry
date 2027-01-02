module

import ComplexGeometry.Surface.Blowup.Numerical.OrthogonalPair
public import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference
public import ComplexGeometry.Surface.Blowup.Canonical.Modification

/-!
# Testing surface Riemann–Roch on an orthogonal pair above a prescribed point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  {ι κ : Type*} (L : LineCocycle E X ι) (P : LineCocycle E X κ)

/-- After the two Serre comparisons, the entire error term on the
original surface is the difference of Euler characteristics of two
pairs of lines on the blowup, with the same determinant and with zero
intersection in each pair. -/
theorem exists_orthogonal_pair_difference
    (hK : (canonicalLine E X).holomorphicEulerChar = structureEulerChar E X)
    (hL : (L.homLine (canonicalLine E X)).holomorphicEulerChar = L.holomorphicEulerChar) :
    ∃ A B : LineCocycle E (PointBlowup e a) (PointBlowup e a),
      A.intersectionNumber (finrank_eq_two e) B = 0 ∧
        L.riemannRochDifference (finrank_eq_two e) =
          A.holomorphicEulerChar + B.holomorphicEulerChar -
          (A.tensor B).holomorphicEulerChar - structureEulerChar E (PointBlowup e a) := by
  obtain ⟨A,B,hAB,he⟩ := exists_orthogonal_euler_pair e a L (L.homLine (canonicalLine E X))
  rw [(L.tensorHomIso _).holomorphicEulerChar_eq, hK, hL, intersectionNumber_homLine_right,
    intersectionNumber_comm _ L (canonicalLine E X)] at he
  refine ⟨A,B,hAB,?_⟩
  rw [riemannRochDifference]
  omega

/-- It suffices to compare orthogonal pairs on any one point blowup. -/
theorem surfaceRiemannRoch_of_orthogonal_pairs
    (hK : (canonicalLine E X).holomorphicEulerChar = structureEulerChar E X)
    (hL : (L.homLine (canonicalLine E X)).holomorphicEulerChar = L.holomorphicEulerChar)
    (h : ∀ A B : LineCocycle E (PointBlowup e a) (PointBlowup e a),
      A.intersectionNumber (finrank_eq_two e) B = 0 →
      (A.tensor B).holomorphicEulerChar + structureEulerChar E (PointBlowup e a) =
        A.holomorphicEulerChar + B.holomorphicEulerChar) :
    2 * (L.holomorphicEulerChar - structureEulerChar E X) =
      L.intersectionNumber (finrank_eq_two e) L -
        (canonicalLine E X).intersectionNumber (finrank_eq_two e) L := by
  obtain ⟨A,B,hAB,he⟩ := exists_orthogonal_pair_difference e a L hK hL
  rw [riemannRochDifference] at he
  have := h A B hAB
  omega

end ComplexGeometry.PointBlowup
