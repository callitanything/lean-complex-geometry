module

import ComplexGeometry.Fibration.Period.Map.TubeMapPullback
import ComplexGeometry.Fibration.Period.Map.TubePeriodMap
import ComplexGeometry.Fibration.Curve.SurjectiveFibers
public import ComplexGeometry.Algebra.Lattice.Complex.NormalizedPeriodPair
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.Fibration.Tube.Integral.IntegralTubeEdge
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import ComplexGeometry.Torus.EllipticCurve.Cohomology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TauCeti.Geometry.Manifold.Algebra.SMul

/-!
# From period classes to a holomorphic surjection on every fiber of a disc tube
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

theorem exists_ellipticMap_of_discClasses {τ : ℂ} (hτ : 0 < τ.im)
    {W : Opens B} (e : ↥W ≃ₜ ℂ) (b : W)
    (hd : ∀ z, p z ∈ W → p z ≠ b.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p z))
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b.val}))
    {n : ℕ} (hn : 0 < n) (x y : integralTubeClasses (⟨p, hp.continuous⟩ : C(M, B)) W)
    (hres : ∀ (a : W) (ha : a.val ∈ regularValueOpen d hp hpr),
      BaseMap.pullConstant (TopCat.ofHom (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) ℤ 1 x =
        n • integralFirstValue (⟨p, hp.continuous⟩ : C(M, B)) hpr a.val ha s ∧
      BaseMap.pullConstant (TopCat.ofHom (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) ℤ 1 y =
        n • integralFirstValue (⟨p, hp.continuous⟩ : C(M, B)) hpr a.val ha t)
    (hxy : τ • integralHolomorphicClass E (fiberTube hp.continuous W) 1 x =
      integralHolomorphicClass E (fiberTube hp.continuous W) 1 y) :
    let V := regularValueOpen d hp hpr
    let T := AddAction.orbitRel.Quotient (normalizedPeriodPair hτ).lattice ℂ
    ∃ f : C(↥(fiberTube hp.continuous W), T), ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f ∧
      Bijective (RationalCohomology.pullback f 1) ∧
      (∀ a : W, Surjective (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a))) ∧
      ∀ a : W, a.val ∈ V → Bijective (RationalCohomology.pullback
        (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) 1) := by
  have hreg : ∀ z, p z ∈ regularValueOpen d hp hpr →
      Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p z) := by
    intro z hz
    exact (mem_regularValueOpen d hp hpr (p z)).mp hz z rfl
  obtain ⟨f, hf, hb⟩ := exists_ellipticMap_of_tubeClasses hp hpr hs hreg h hτ hn x y hres hxy
  refine ⟨f, hf, bijective_rationalPullback_of_regularFiber hp hpr hs hc d h e b hd hi f hb, ?_, hb⟩
  have hy : 0 < Module.finrank ℚ
      (RationalCohomology (AddAction.orbitRel.Quotient (normalizedPeriodPair hτ).lattice ℂ) 1) := by
    rw [finrank_rationalCohomology_ellipticCurve]
    decide
  intro a
  exact surjective_fibers_of_injective_rationalPullback hp hpr hs d f hf hy hc
    (fun c hc ↦ (hb c hc).injective) a

end ComplexGeometry
