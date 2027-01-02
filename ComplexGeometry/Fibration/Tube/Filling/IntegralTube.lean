module

import ComplexGeometry.Fibration.IntegralFrame.RegularIntegralFrame
import ComplexGeometry.Fibration.LocalProduct.RegularProducts
import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelSurjection
import ComplexGeometry.Topology.Cohomology.Rational.RationalDualMap
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# An integral frame gives surjectivity onto the cohomology of a regular fiber
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E D : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hpr : IsProperMap p) (hs : Surjective p) [SecondCountableTopology X]
  {U : Opens B} [SecondCountableTopology ↥U]
  (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

attribute [local instance] push_leftExact push_additive enough has_ext

include hs hd

variable {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U}
  (h : IsIntegralFrame (⟨p, hp.continuous⟩ : C(X, B)) hpr s t) (a : U) (D' : PlaneCover a)

include h D'

theorem surjective_rationalPullback_of_integralFrame :
    Surjective (RationalCohomology.pullback (inclusionInTube (⟨p, hp.continuous⟩ : C(X, B)) a) 1) := by
  let : CompactSpace ↥(p ⁻¹' {a.val}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  exact surjective_rationalPullback_of_evaluateFiber a (hasLocalProducts_tube hp hpr hs hd) D'
    (surjective_evaluateFiber_of_integralFrame hp hpr hs hd h a)

theorem injective_rationalHomology_of_integralFrame :
    Injective (RationalHomology.map (inclusionInTube (⟨p, hp.continuous⟩ : C(X, B)) a) 1) := by
  exact (RationalCohomology.surjective_pullback_iff (inclusionInTube (⟨p, hp.continuous⟩ : C(X, B)) a) 1).mp
    (surjective_rationalPullback_of_integralFrame hp hpr hs hd h a D')

end ComplexGeometry
