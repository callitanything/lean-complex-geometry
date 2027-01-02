module

import ComplexGeometry.Surface.Blowup.Numerical.EulerProduct
public import ComplexGeometry.Surface.Blowup.Numerical.SignedTransform

/-!
# Reduction of the Euler product formula to a single orthogonal pair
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

/-- The new pair can always be presented on point-indexed covers,
independently of the index types of the original two lines. -/
theorem exists_orthogonal_euler_pair :
    ∃ A B : LineCocycle E (PointBlowup e a) (PointBlowup e a),
      A.intersectionNumber (finrank_eq_two e) B = 0 ∧
        (A.tensor B).holomorphicEulerChar - A.holomorphicEulerChar - B.holomorphicEulerChar +
            structureEulerChar E (PointBlowup e a) =
          (L.tensor P).holomorphicEulerChar - L.holomorphicEulerChar - P.holomorphicEulerChar +
            structureEulerChar E X - L.intersectionNumber (finrank_eq_two e) P := by
  let m := L.intersectionNumber (finrank_eq_two e) P
  let A := signedTransform e a L m
  let B := signedTransform e a P 1
  refine ⟨A.centered, B.centered, ?_, ?_⟩
  · rw [A.centeredIso.intersectionNumber_left, B.centeredIso.intersectionNumber_right]
    exact (eulerProduct_iff e a L P).1
  · rw [(A.centeredIso.tensor B.centeredIso).holomorphicEulerChar_eq,
      A.centeredIso.holomorphicEulerChar_eq, B.centeredIso.holomorphicEulerChar_eq]
    simpa only [mul_one] using holomorphicEulerChar_tensor_signedTransform e a L P m 1

theorem eulerProduct_of_orthogonal_pairs
    (h : ∀ A B : LineCocycle E (PointBlowup e a) (PointBlowup e a),
      A.intersectionNumber (finrank_eq_two e) B = 0 →
      (A.tensor B).holomorphicEulerChar + structureEulerChar E (PointBlowup e a) =
        A.holomorphicEulerChar + B.holomorphicEulerChar) :
    (L.tensor P).holomorphicEulerChar - L.holomorphicEulerChar - P.holomorphicEulerChar +
      structureEulerChar E X = L.intersectionNumber (finrank_eq_two e) P := by
  obtain ⟨A,B,hAB,he⟩ := exists_orthogonal_euler_pair e a L P
  have h' := h A B hAB
  omega

end ComplexGeometry.PointBlowup
