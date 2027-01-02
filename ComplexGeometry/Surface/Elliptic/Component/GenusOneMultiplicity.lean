module

import ComplexGeometry.Surface.Elliptic.Multiple.ReducedMultipleFiber
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
import ComplexGeometry.Surface.Fibration.Divisor.FiberGenus
import ComplexGeometry.Surface.Fibration.Intersection.FiberNumericalClass

/-!
# Equal component multiplicities from one regular fiber of genus one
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
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor
namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] (d : finrank ℂ E = 2)

variable [PreconnectedSpace X] [CompactSpace X] [CompactSpace B] [ConnectedSpace B]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hg : (regularFiberAtlas e hp c hd).genus = 1)
  (hmin : IsRelativelyMinimal E p) (hm : 1 < D.multiplicity)

include hc hg

omit [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] in
theorem canonical_degree_of_genus_one :
    D.degree d (canonicalLine E X) = 0 := by
  rw [← D.fiber_arithmeticGenus hp b d,
    arithmeticGenus_eq_finrank_fiber hp b hp.continuous.isProperMap hc d,
    finrank_divisorStructure_fiber_eq_genus hp c hc e hd b,hg]
  norm_num

include hmin hm

theorem primitive_isReduced_of_genus_one :
    D.primitiveLine.IsReducedSection D.primitiveSection (p ⁻¹' {b}) := by
  have d : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  exact D.primitive_isReduced_of_multiple hp b hc d hmin
    (D.canonical_degree_of_genus_one hp b hc d e c hd hg) hm

theorem weight_eq_multiplicity_of_genus_one
    (i : ↥(divisorComponents (fiberDivisorSection hp b))) : D.weight i = D.multiplicity := by
  have d : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  exact D.weight_eq_multiplicity_of_multiple hp b hc d hmin
    (D.canonical_degree_of_genus_one hp b hc d e c hd hg) hm i

end LineCocycle.IsCompactDivisor

end ComplexGeometry
