module

import ComplexGeometry.Fibration.Period.Map.DiscEllipticMap
import ComplexGeometry.Fibration.Tube.Period.SmallPeriodClasses
public import ComplexGeometry.Algebra.Lattice.Complex.NormalizedPeriodPair
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalIntegralMap
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# Holomorphic maps to an elliptic curve near an irreducible fiber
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

theorem exists_disc_ellipticMap_curve (b : B)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b}))
    {O : Opens B} (hb : b ∈ O) {g : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) O}
    (hg : HolomorphicModule.IsFrame _ g) {τ : ℂ} (htau : 0 < τ.im)
    (hτ : (show HolomorphicFunction ℂ (regularValueOpen d hp hpr) from
        ⟨fun _ ↦ τ, contMDiff_const⟩) •
        localIntegralToHolomorphic hp _ s = localIntegralToHolomorphic hp _ t) :
    let V := regularValueOpen d hp hpr
    let T := AddAction.orbitRel.Quotient (normalizedPeriodPair htau).lattice ℂ
    ∃ W : Opens B, b ∈ W ∧ W ≤ O ∧ Nonempty (↥W ≃ₜ ℂ) ∧
      (∀ z, p z ∈ W → p z ≠ b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p z)) ∧
      ∃ f : C(↥(fiberTube hp.continuous W), T), ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f ∧
        Bijective (RationalCohomology.pullback f 1) ∧
        (∀ a : W, Surjective (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a))) ∧
        ∀ a : W, a.val ∈ V → Bijective (RationalCohomology.pullback
          (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) 1) := by
  obtain ⟨W, hbW, hWO, ⟨e⟩, hd, n, hn, x, y, hres, hxy⟩ :=
    exists_disc_period_classes_curve hp hpr hs hc d h b hi hb hg τ hτ
  obtain ⟨f, hf, hglobal, hsur, hreg⟩ :=
    exists_ellipticMap_of_discClasses hp hpr hs hc d h htau e ⟨b, hbW⟩ hd hi hn x y hres hxy
  exact ⟨W, hbW, hWO, ⟨e⟩, hd, f, hf, hglobal, hsur, hreg⟩

end ComplexGeometry
