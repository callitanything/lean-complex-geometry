module

import ComplexGeometry.Surface.Elliptic.Adjunction.SmoothFiberCoefficient
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Elliptic.Multiple.ReducedMultipleFiber
import ComplexGeometry.Surface.Fibration.Divisor.FiberFactorDegree
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveGenus
import ComplexGeometry.Surface.Normalization.SmoothNormalization

/-!
# The coefficient of a vertical factor when the multiple support is smooth
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  [CompactSpace X] (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor
namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] (d : finrank ℂ E = 2)
  {κ : Type*} (A : LineCocycle ℂ B κ)
  {n : ℕ} {f : (D.primitiveLine.power n).Hom ((A.pullback hp).homLine (canonicalLine E X))}
  (hf : ∀ x, p x = b → f.val x ≠ 0)
  (hmin : IsRelativelyMinimal E p)

include hc hf d

omit [CompactSpace X] in
omit [T2Space B] in
theorem degree_canonical_of_fiber_factor :
    D.degree d (canonicalLine E X) = 0 :=
  D.degree_of_factor_on_fiber hp b hc d A hf D (fun x ↦ (fiberDivisorSection_zero_iff hp b x).mp)

omit [T2Space B] in
theorem primitive_genus_of_fiber_factor :
    arithmeticGenus D.primitiveSection = 1 :=
  D.primitive_arithmeticGenus_eq_one d (connected_fiber_support hp b (hc b)).nonempty
    (D.fiber_self_intersection hp b d) (D.degree_canonical_of_fiber_factor hp b hc d A hf)

include hmin in
theorem coefficient_of_smooth (hn : n < D.multiplicity)
    (hs : 1 < D.multiplicity → IsSmoothHypersurface ℂ E (p ⁻¹' {b})) :
    n + 1 = D.multiplicity := by
  by_cases hm : 1 < D.multiplicity
  · have hr := D.primitive_isReduced_of_multiple hp b hc d hmin
      (D.degree_canonical_of_fiber_factor hp b hc d A hf) hm
    exact D.coefficient_of_defining hp b hp.continuous.isProperMap hc d A hf
      (D.primitive_genus_of_fiber_factor hp b hc d A hf) hn
      (hr.isDefiningSection d (hs hm))
  · omega

end LineCocycle.IsCompactDivisor

end ComplexGeometry
