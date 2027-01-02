module

import ComplexGeometry.Sheaf.Period.Integral.IntegralEvaluation
import ComplexGeometry.Sheaf.Module.Rank.FrameEvaluation
import ComplexGeometry.Fibration.LocalProduct.RegularFiberHomology
import ComplexGeometry.Fibration.LocalProduct.RegularFiberContractible
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelFiberClasses
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# Integral generators realize every parallel rational value on a regular fiber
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
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hpr : IsProperMap p) (hs : Surjective p) [SecondCountableTopology X]
  {U : Opens B}
  (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

attribute [local instance] push_leftExact push_additive enough has_ext

include hs hd

theorem surjective_evaluateFiber_of_integralFrame
    {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U}
    (h : IsIntegralFrame (⟨p, hp.continuous⟩ : C(X, B)) hpr s t) (a : U) :
    Surjective (evaluateFiber (⟨p, hp.continuous⟩ : C(X, B)) a 1) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let : StronglyLocallyContractibleSpace X := stronglyLocallyContractible_of_real_model E X
  have hreg (b : U) : ∀ x, p x = b.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x) := by
    intro x hx
    apply hd x
    rw [hx]
    exact b.property
  have hF (b : U) : LocallyContractibleSpace ↥(p ⁻¹' {b.val}) :=
    locallyContractible_regularFiber hp b.val (hs b.val) (hreg b)
  let : CompactSpace ↥(p ⁻¹' {a.val}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  let : Module.Finite ℤ (IntegralHomology ↥(p ⁻¹' {a.val}) 1) :=
    moduleFinite_integralHomology_regularFiber hp a.val (hs a.val) (hreg a) 1
  exact surjective_evaluateFiber_of_integralFirstValue _ hpr hF a (h.surjective_value _ hpr a)

end ComplexGeometry
