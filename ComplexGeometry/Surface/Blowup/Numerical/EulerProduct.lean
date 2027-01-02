module

import ComplexGeometry.Surface.Blowup.Numerical.SignedTensor
public import ComplexGeometry.Surface.Blowup.Numerical.SignedTransform
import ComplexGeometry.Surface.Blowup.DirectImage.Cohomology

/-!
# The second difference of holomorphic Euler characteristics under a blowup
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

theorem holomorphicEulerChar_tensor_signedTransform (m n : ℤ) :
    ((signedTransform e a L m).tensor (signedTransform e a P n)).holomorphicEulerChar -
        (signedTransform e a L m).holomorphicEulerChar -
        (signedTransform e a P n).holomorphicEulerChar + structureEulerChar E (PointBlowup e a) =
      (L.tensor P).holomorphicEulerChar - L.holomorphicEulerChar - P.holomorphicEulerChar +
        structureEulerChar E X - m * n := by
  obtain ⟨u⟩ := signedTransform_tensor e a L P m n
  rw [u.holomorphicEulerChar_eq, structureEulerChar_eq]
  linarith only [holomorphicEulerChar_signedTransform e a L m,
    holomorphicEulerChar_signedTransform e a P n,
    holomorphicEulerChar_signedTransform e a (L.tensor P) (m+n)]

/-- Two arbitrary lines give an orthogonal pair on a single blowup.
The left side uses the determinant of the new pair and a trivial line. -/
theorem eulerProduct_iff :
    let d := finrank_eq_two e
    let A := signedTransform e a L (L.intersectionNumber d P)
    let B := signedTransform e a P 1
    A.intersectionNumber d B = 0 ∧
    ((A.tensor B).holomorphicEulerChar + structureEulerChar E (PointBlowup e a) =
        A.holomorphicEulerChar + B.holomorphicEulerChar ↔
      (L.tensor P).holomorphicEulerChar - L.holomorphicEulerChar - P.holomorphicEulerChar +
        structureEulerChar E X = L.intersectionNumber d P) := by
  dsimp only
  constructor
  · rw [intersectionNumber_signedTransform, mul_one, sub_self]
  · have h := holomorphicEulerChar_tensor_signedTransform e a L P
      (L.intersectionNumber (finrank_eq_two e) P) 1
    rw [mul_one] at h
    omega

end ComplexGeometry.PointBlowup
