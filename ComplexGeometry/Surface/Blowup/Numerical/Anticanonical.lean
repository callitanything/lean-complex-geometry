module

import ComplexGeometry.Surface.Blowup.Numerical.OrthogonalPair
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.Blowup.Canonical.Modification

/-!
# The anticanonical term via two lines of intersection zero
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

/-- In the anticanonical calculation only duality for the structure
sheaf is used. The defect has this sign since the intersection of the
canonical and anticanonical lines is minus the canonical square. -/
theorem exists_orthogonal_anticanonical_pair
    (hK : (canonicalLine E X).holomorphicEulerChar = structureEulerChar E X) :
    ∃ A B : LineCocycle E (PointBlowup e a) (PointBlowup e a),
      A.intersectionNumber (finrank_eq_two e) B = 0 ∧
        ((canonicalLine E X).power (-1 : ℤ)).holomorphicEulerChar -
            structureEulerChar E X - canonicalSquare X (finrank_eq_two e) =
          A.holomorphicEulerChar + B.holomorphicEulerChar -
          (A.tensor B).holomorphicEulerChar - structureEulerChar E (PointBlowup e a) := by
  let K := canonicalLine E X
  obtain ⟨A,B,hAB,he⟩ := exists_orthogonal_euler_pair e a (K.power (-1)) K
  rw [K.dualTensor.holomorphicEulerChar_eq, intersectionNumber_power_left] at he
  refine ⟨A,B,hAB,?_⟩
  dsimp only [K] at he
  rw [hK] at he
  rw [canonicalSquare_eq_intersectionNumber]
  unfold structureEulerChar at *
  omega

end ComplexGeometry.PointBlowup
