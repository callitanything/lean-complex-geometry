module

import ComplexGeometry.Sheaf.Period.EllipticCurve.TranslationClass
import ComplexGeometry.Sheaf.Period.EllipticCurve.HolomorphicTranslationMap
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# Realizing locally constant classes by pullback from a translation quotient
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open ANNS.ChapterII
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] {P : Type} [AddCommGroup P]
  {L : Submodule ℤ ℂ} [DiscreteTopology L] (k : P →+ ℂ)

theorem exists_holomorphic_pullback_of_class_eq_zero
    (hinj : Function.Injective k) (hk : ∀ z, z ∈ L ↔ ∃ a, k a = z) :
    ∃ c : Hs (GX (TopCat.of (AddAction.orbitRel.Quotient L ℂ)) P) 1,
      ∀ y : Hs (GX (TopCat.of X) P) 1, constantHolomorphicClass E X k 1 y = 0 →
        ∃ (f : X → AddAction.orbitRel.Quotient L ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f),
          BaseMap.pullConstant (TopCat.ofHom ⟨f, hf.continuous⟩) P 1 c = y := by
  obtain ⟨c, hc⟩ := exists_translationClass k hinj (fun z hz ↦ (hk z).mp hz)
  refine ⟨c, ?_⟩
  intro y hy
  obtain ⟨U, hU, hu, z, hz, hzy, g, f, hf, hfg, hdiff⟩ :=
    exists_translationMap_of_class_eq_zero k (fun a ↦ (hk _).mpr ⟨a, rfl⟩) y hy
  refine ⟨f, hf, ?_⟩
  exact (hc (TopCat.ofHom ⟨f, hf.continuous⟩) hU hu z hz (fun i ↦ g i)
    (fun i ↦ (g i).contMDiff.continuous) hfg hdiff).trans hzy

end ComplexGeometry
