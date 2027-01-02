module

import ComplexGeometry.Fibration.Tube.Filling.Injectivity
import ComplexGeometry.Fibration.IntegralFrame.DiscIntegralFrame
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
import ComplexGeometry.Fibration.Plane.PlaneTube
import ComplexGeometry.Topology.Cohomology.Rational.RationalDualMap

/-!
# Rational cohomology of a disc tube with irreducible central fiber

A frame on an open set of regular values containing the punctured disc
suffices. If that open set includes the center the result applies there too.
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

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  {U : Opens B} (e : ↥U ≃ₜ ℂ) [SecondCountableTopology M]
  {V : Opens B} (hd : ∀ x, p x ∈ V → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(M, B)) V}
  (h : IsIntegralFrame (⟨p, hp.continuous⟩ : C(M, B)) hpr s t)

attribute [local instance] push_leftExact push_additive enough has_ext

include hs e hd h

variable (b : U) (i : ∀ y ∈ U, y ≠ b.val → y ∈ V)
  (hc : ∀ y ∈ U, IsPreconnected (p ⁻¹' {y}))
  (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b.val})) (a : U) (ha : a.val ∈ V)

include i hc hi ha

theorem bijective_rationalHomology_inclusionInTube_of_integralFrame :
    Bijective (RationalHomology.map (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a) 1) := by
  constructor
  · by_cases hab : a.val = b.val
    · have hUV : U ≤ V := by
        intro y hy
        by_cases hyb : y = b.val
        · rw [hyb, ← hab]
          exact ha
        · exact i y hy hyb
      exact injective_rationalHomology_disc_of_integralFrame hp hpr hs e hd h hUV a
    · let W : Opens B := ⟨(U : Set B) \ {b.val}, U.isOpen.sdiff isClosed_singleton⟩
      have hw : ∀ y, y ∈ W ↔ y ∈ U ∧ y ≠ b.val := by
        intro y
        simp [W]
      have hWV : W ≤ V := fun y hy ↦ i y ((hw y).mp hy).1 ((hw y).mp hy).2
      let a' : W := ⟨a.val, (hw a.val).mpr ⟨a.property, hab⟩⟩
      have hinj := injective_rationalHomology_puncturedDisc_of_integralFrame hp hpr hs e hd h b hw hWV a'
      have hh := injective_rationalHomology_inclusionInTube_of_puncturedDisc
        hp hpr hs e b hw a' hc hi hinj
      exact hh
  · exact surjective_rationalHomology_inclusionInTube hp hpr hs e b
      (fun x hx hn ↦ hd x (i (p x) hx hn)) a (fun x hx ↦ hd x (hx.symm ▸ ha)) hc

theorem bijective_rationalPullback_inclusionInTube_of_integralFrame :
    Bijective (RationalCohomology.pullback
      (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a) 1) := by
  exact (RationalCohomology.bijective_pullback_iff _ 1).mpr
    (bijective_rationalHomology_inclusionInTube_of_integralFrame hp hpr hs e hd h b i hc hi a ha)

end ComplexGeometry
