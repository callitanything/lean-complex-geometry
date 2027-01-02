module

import ComplexGeometry.Fibration.Period.Map.PeriodMapPullback
public import ComplexGeometry.Fibration.Tube.Integral.IntegralTubeEdge
public import ComplexGeometry.Fibration.IntegralFrame.Basic
import ComplexGeometry.Fibration.LocalProduct.RegularFiberHomology
import ComplexGeometry.Fibration.LocalProduct.RegularFiberContractible
public import ComplexGeometry.Algebra.Lattice.Complex.NormalizedPeriodPair
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# A holomorphic map to one elliptic curve on an open tube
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
  {U : Opens B}
  {V : Opens B} (hd : ∀ x, p x ∈ V → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(M, B)) V}
  (h : IsIntegralFrame (⟨p, hp.continuous⟩ : C(M, B)) hpr s t)

attribute [local instance] push_leftExact push_additive enough has_ext

include hs hd h

omit [T2Space B] in
theorem exists_ellipticMap_of_tubeClasses {τ : ℂ} (hτ : 0 < τ.im)
    {n : ℕ} (hn : 0 < n) (x y : integralTubeClasses (⟨p, hp.continuous⟩ : C(M, B)) U)
    (hres : ∀ (a : U) (ha : a.val ∈ V),
      BaseMap.pullConstant (TopCat.ofHom (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) ℤ 1 x =
        n • integralFirstValue (⟨p, hp.continuous⟩ : C(M, B)) hpr a.val ha s ∧
      BaseMap.pullConstant (TopCat.ofHom (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) ℤ 1 y =
        n • integralFirstValue (⟨p, hp.continuous⟩ : C(M, B)) hpr a.val ha t)
    (hxy : τ • integralHolomorphicClass E (fiberTube hp.continuous U) 1 x =
      integralHolomorphicClass E (fiberTube hp.continuous U) 1 y) :
    let T := AddAction.orbitRel.Quotient (normalizedPeriodPair hτ).lattice ℂ
    ∃ f : C(↥(fiberTube hp.continuous U), T), ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f ∧
      ∀ a : U, a.val ∈ V → Bijective (RationalCohomology.pullback
        (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) 1) := by
  obtain ⟨f, hf, hperiod⟩ := exists_ellipticMap_of_periodClasses hτ x y hxy
  refine ⟨⟨f, hf.continuous⟩, hf, ?_⟩
  intro a ha
  have hreg : ∀ z, p z = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p z) := by
    intro z hz
    exact hd z (hz.symm ▸ ha)
  let : CompactSpace ↥(p ⁻¹' {a.val}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  let : ParacompactSpace ↥(p ⁻¹' {a.val}) := inferInstance
  let : Module.Finite ℤ (IntegralHomology ↥(p ⁻¹' {a.val}) 1) :=
    moduleFinite_integralHomology_regularFiber hp a.val (hs a.val) hreg 1
  exact hperiod ↥(p ⁻¹' {a.val}) (locallyContractible_regularFiber hp a.val (hs a.val) hreg)
    (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)
    (integralFirstValue _ hpr a.val ha s) (integralFirstValue _ hpr a.val ha t)
    (h ⟨a.val, ha⟩) n hn (hres a ha).1 (hres a ha).2

end ComplexGeometry
