module

import ComplexGeometry.Surface.Blowup.Pencil.SimpleBasePoint
import ComplexGeometry.Curve.LinearSeries.PencilIsomorphism
public import ComplexGeometry.LineBundle.Meromorphic.PencilMap
public import ComplexGeometry.Surface.Exceptional.ExceptionalMultiplicity
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Blowup.Transform.TangentDivisor

/-!
# Resolving a transverse pencil and restricting it to the exceptional curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup

open Module LineCocycle

open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι}
  (e : E ≃L[ℂ] ℂ × ℂ) (a : M) (s t : H.sections)

/-- Sections obtained by removing one copy of the exceptional divisor
from both generators, with the two identities in the original frames. -/
structure PencilResolution where
  numerator : (transformLine e a H 1).sections
  denominator : (transformLine e a H 1).sections
  free : commonZeros numerator denominator = ∅
  numerator_mul : ∀ x, numerator.val x * (exceptionalSection e a).val x = s.val (blowdown e a x)
  denominator_mul : ∀ x, denominator.val x * (exceptionalSection e a).val x = t.val (blowdown e a x)

theorem nonempty_pencilResolution
    (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hz : commonZeros s t = {a})
    (hi : Injective ((sectionDifferential s a).prod (sectionDifferential t a))) :
    Nonempty (PencilResolution e a s t) := by
  obtain ⟨u,v,h,hs,ht⟩ := exists_free_transform_of_simple_basePoint e a hu hz hi
  exact ⟨⟨u,v,h,hs,ht⟩⟩

namespace PencilResolution

variable {e a s t} (D : PencilResolution e a s t)

/-- The ratio of the strict transforms. -/
def projection : PointBlowup e a → RiemannSphere :=
  pencilMap D.numerator D.denominator D.free

omit [CompactSpace M] [ConnectedSpace M] in
theorem holomorphic : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ D.projection :=
  contMDiff_pencilMap _ _ _

omit [CompactSpace M] [ConnectedSpace M] in
theorem exceptional_degree_one :
    Bijective (D.projection ∘ exceptional e a) ∧
      ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ) (D.projection ∘ exceptional e a) x) := by
  apply pencilMap_degree_one D.free (contMDiff_exceptional e a)
  exact (transformLine_degree e a H 1).trans (by simp)

omit [CompactSpace M] [ConnectedSpace M] in
theorem surjective : Surjective D.projection :=
  Surjective.of_comp D.exceptional_degree_one.1.2

end PencilResolution

end ComplexGeometry.PointBlowup
