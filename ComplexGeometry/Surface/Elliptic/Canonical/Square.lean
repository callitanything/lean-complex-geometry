module

import ComplexGeometry.Surface.Elliptic.Canonical.PowerPullback
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.Fibration.Intersection.FiberNumericalClass
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound
import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection

/-!
# Vanishing of the canonical square on a relatively minimal elliptic surface
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)

include f

open LineCocycle

theorem intersectionNumber_pullback_eq_zero {ι κ : Type*}
    (A : LineCocycle ℂ B ι) (K : LineCocycle ℂ B κ) :
    (A.pullback f.holomorphic).intersectionNumber f.dimension (K.pullback f.holomorphic) = 0 := by
  obtain ⟨_,_,_⟩ := f.base_properties
  let b := Classical.choice f.nonempty
  have D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  have h := D.degree_fiber_zero f.holomorphic b f.dimension K
  rw [D.degree_eq_intersectionNumber,intersectionNumber_comm,intersectionNumber] at h
  rw [intersectionNumber,eulerClass_pullback_of_degree f.holomorphic b A,map_zsmul,
    LinearMap.smul_apply,h,smul_zero]

/-- BHPV VI §5, p. 256, (i). The proof uses the canonical power and
intersection numbers, independently of the Euler characteristic bound. -/
theorem canonicalSquare_eq_zero (hm : IsRelativelyMinimal E p) :
    canonicalSquare X f.dimension = 0 := by
  obtain ⟨n,ι,A,hn,⟨e⟩⟩ := f.exists_canonical_power_pullback hm
  have h := f.intersectionNumber_pullback_eq_zero A A
  rw [e.intersectionNumber_left,e.intersectionNumber_right,intersectionNumber_power_left,
    intersectionNumber_power_right] at h
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn')).resolve_left hn'

end ComplexGeometry.IsEllipticFibration
