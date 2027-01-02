module

import ComplexGeometry.LineBundle.Euler.EulerOperations
import ComplexGeometry.LineBundle.Chern.Intersection
public import ComplexGeometry.LineBundle.Chern.Comparison
public import ComplexGeometry.Surface.Intersection.Pairing.IntersectionCup
public import ComplexGeometry.Topology.Cohomology.Linear.AbelianGroups
import ComplexGeometry.LineBundle.Euler.TensorAdditivity

/-!
# Intersection of arbitrary holomorphic lines on a compact complex surface
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

open TauCeti Module

variable {E X : Type} {ι κ τ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] (hd : finrank ℂ E = 2)
  (L : LineCocycle E X ι) (K : LineCocycle E X κ) (P : LineCocycle E X τ)

/-- Intersection number with the complex orientation. On a connected surface the first
Chern classes give the same number, by `intersectionNumber_eq_chern`. -/
@[expose] def intersectionNumber : ℤ := surfaceIntersectionForm X hd L.eulerClass K.eulerClass

/-- Intersection numbers of two lines on a compact Hausdorff complex surface are symmetric. -/
theorem intersectionNumber_comm :
    L.intersectionNumber hd K = K.intersectionNumber hd L :=
  surfaceIntersectionForm_comm hd _ _

/-- On a connected surface, the intersection number is the pairing of the integral first Chern classes. -/
theorem intersectionNumber_eq_chern [ConnectedSpace X] :
    L.intersectionNumber hd K = surfaceIntersectionForm X hd
      (Singular.integralEvaluationEquiv X 2 L.firstChernLift)
      (Singular.integralEvaluationEquiv X 2 K.firstChernLift) :=
  (surfaceIntersectionForm_firstChernLift hd L K).symm

/-- Intersection is additive under tensor products in the first argument. -/
theorem intersectionNumber_tensor_left :
    (L.tensor K).intersectionNumber hd P =
      L.intersectionNumber hd P + K.intersectionNumber hd P := by
  simp only [intersectionNumber,eulerClass_tensor,map_add,LinearMap.add_apply]

/-- Intersection is additive under tensor products in the second argument. -/
theorem intersectionNumber_tensor_right :
    L.intersectionNumber hd (K.tensor P) =
      L.intersectionNumber hd K + L.intersectionNumber hd P := by
  simp only [intersectionNumber,eulerClass_tensor,map_add]

/-- Intersection with a homomorphism line in the first argument is the corresponding difference. -/
theorem intersectionNumber_homLine_left :
    (L.homLine K).intersectionNumber hd P =
      K.intersectionNumber hd P - L.intersectionNumber hd P := by
  simp only [intersectionNumber,eulerClass_homLine,map_sub,LinearMap.sub_apply]

/-- Intersection with a homomorphism line in the second argument is the corresponding difference. -/
theorem intersectionNumber_homLine_right :
    L.intersectionNumber hd (K.homLine P) =
      L.intersectionNumber hd P - L.intersectionNumber hd K := by
  simp only [intersectionNumber,eulerClass_homLine,map_sub]

/-- An integer power in the first argument scales the intersection number by that integer. -/
theorem intersectionNumber_power_left (m : ℤ) :
    (L.power m).intersectionNumber hd K = m * L.intersectionNumber hd K := by
  simp only [intersectionNumber,eulerClass_power,map_zsmul,LinearMap.smul_apply,zsmul_eq_mul,Int.cast_id]

/-- An integer power in the second argument scales the intersection number by that integer. -/
theorem intersectionNumber_power_right (m : ℤ) :
    L.intersectionNumber hd (K.power m) = m * L.intersectionNumber hd K := by
  simp only [intersectionNumber,eulerClass_power,map_zsmul,zsmul_eq_mul,Int.cast_id]

variable {L K}

theorem Iso.intersectionNumber_left (u : L.Iso K) :
    L.intersectionNumber hd P = K.intersectionNumber hd P := by
  rw [intersectionNumber,intersectionNumber,u.eulerClass_eq]

theorem Iso.intersectionNumber_right (u : L.Iso K) :
    P.intersectionNumber hd L = P.intersectionNumber hd K := by
  rw [intersectionNumber,intersectionNumber,u.eulerClass_eq]

variable {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] {i : B → X}

theorem intersectionNumber_eq_degreeOnCurve (L : LineCocycle E X ι)
    (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (he : Topology.IsEmbedding i)
    (hd' : ∀ b, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b)) {s : K.sections}
    (hs : IsDefiningSection s (range i)) :
    L.intersectionNumber hd K = L.degreeOnCurve hi :=
  (L.degreeOnCurve_eq_cup_of_defining hi he hd' hs hd).symm

end LineCocycle

end ComplexGeometry
