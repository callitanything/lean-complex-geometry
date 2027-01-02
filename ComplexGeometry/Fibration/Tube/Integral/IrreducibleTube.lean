module

import ComplexGeometry.Fibration.Tube.Filling.FilledFrame
import ComplexGeometry.Sheaf.Fiber.Rank.RegularRestriction
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
import ComplexGeometry.Curve.Topology.CurveHomology

/-!
# Rational restriction is an isomorphism on a regular fiber of a disc tube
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

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  [ConnectedSpace M] [SecondCountableTopology M] [Nontrivial B]
  (hc : ∀ y, (∀ x, p x = y → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {y}))
  (d : E ≃ₗ[ℂ] F × ℂ)
  {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(M, B)) (regularValueOpen d hp hpr)}
  (h : IsIntegralFrame (⟨p, hp.continuous⟩ : C(M, B)) hpr s t)

attribute [local instance] push_leftExact push_additive enough has_ext

include hs hc h

variable {U : Opens B} (e : ↥U ≃ₜ ℂ) (b : U)
  (hd : ∀ x, p x ∈ U → p x ≠ b.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b.val}))
  (a : U) (ha : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))

include e hd hi ha

theorem bijective_rationalPullback_tube_curve :
    Bijective (RationalCohomology.pullback
      (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a) 1) := by
  apply bijective_rationalPullback_inclusionInTube_of_integralFrame hp hpr hs e
    (fun x hx ↦ (mem_regularValueOpen d hp hpr (p x)).mp hx x rfl) h b
  · intro y hy hne
    apply (mem_regularValueOpen d hp hpr y).mpr
    intro x hx
    exact hd x (hx.symm ▸ hy) (hx ▸ hne)
  · intro y _
    exact (isConnected_fiber_curve hp hs hc hpr y).isPreconnected
  · exact hi
  · exact (mem_regularValueOpen d hp hpr a.val).mpr ha

theorem bijective_pullConstant_regular_tube_curve :
    Bijective (BaseMap.pullConstant (TopCat.ofHom (inclusionInTube
      (⟨p, hp.continuous⟩ : C(M, B)) a)) ℚ 1) := by
  exact bijective_pullConstant_regular_tube_of_rationalPullback hp hpr a (hs a.val) ha
    (bijective_rationalPullback_tube_curve hp hpr hs hc d h e b hd hi a ha)

end ComplexGeometry
