module

import ComplexGeometry.Fibration.Tube.Integral.IrreducibleTube
import ComplexGeometry.Topology.Cohomology.Rational.CancelRationalPullback
import ComplexGeometry.Fibration.PuncturedDisc.RegularDiscCover
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# Detecting the pullback of a map on a disc tube by a regular fiber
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

theorem bijective_rationalPullback_of_regularFiber
    {W : Opens B} (e : ↥W ≃ₜ ℂ) (b : W)
    (hd : ∀ z, p z ∈ W → p z ≠ b.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p z))
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b.val}))
    {Y : Type} [TopologicalSpace Y] (f : C(↥(fiberTube hp.continuous W), Y))
    (hf : ∀ a : W, a.val ∈ regularValueOpen d hp hpr →
      Bijective (RationalCohomology.pullback
        (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) 1)) :
    Bijective (RationalCohomology.pullback f 1) := by
  have hr : ∀ y ∈ W, y ≠ b.val → y ∈ regularValueOpen d hp hpr := by
    intro y hy hne
    apply (mem_regularValueOpen d hp hpr y).mpr
    intro x hx
    exact hd x (hx.symm ▸ hy) (hx ▸ hne)
  obtain ⟨a⟩ := nonempty_disc_inter e b hr
  let a' : W := ⟨a.val, a.property.1⟩
  have ha : ∀ x, p x = a'.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) :=
    (mem_regularValueOpen d hp hpr a'.val).mp a.property.2
  exact bijective_rationalPullback_of_comp 1
    (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a') f
    (bijective_rationalPullback_tube_curve hp hpr hs hc d h e b hd hi a' ha)
    (hf a' a.property.2)

end ComplexGeometry
