module

import ComplexGeometry.Sheaf.Function.HolomorphicPrimitive
import ComplexGeometry.Manifold.Translation.TranslationGluing
public import ANNS.ChapterII.TransitionEdges
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
public import ComplexGeometry.Torus.TranslationProjection

/-!
# Realization of a locally constant class by a holomorphic map to a translation quotient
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

theorem exists_translationMap_of_class_eq_zero
    (hl : ∀ a, k a ∈ L) (y : Hs (GX (TopCat.of X) P) 1)
    (hy : constantHolomorphicClass E X k 1 y = 0) :
    ∃ (U : X → Opens X) (_ : ∀ i, i ∈ U i) (hu : iSup U = ⊤)
      (z : A (GX (TopCat.of X) P) U 1) (hz : d (GX (TopCat.of X) P) U 1 z = 0),
      kappa (GX (TopCat.of X) P) 1 hu (cl z hz) = y ∧
      ∃ (g : ∀ i, HolomorphicFunction E (U i)) (f : X → AddAction.orbitRel.Quotient L ℂ),
        ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f ∧
        (∀ (i : X) (x : U i), f x.val = translationProjection L (g i x)) ∧
        ∀ (i j x : X) (hi : x ∈ U i) (hj : x ∈ U j),
          k (Transition.value z i j x) = g j ⟨x, hj⟩ - g i ⟨x, hi⟩ := by
  obtain ⟨U, hU, hu, z, hz, hzy, g, hg⟩ :=
    exists_holomorphic_primitive_of_class_eq_zero k y hy
  have hdiff (i j x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      k (Transition.value z i j x) = g j ⟨x, hj⟩ - g i ⟨x, hi⟩ := by
    let V := U i ⊓ U j
    have hx : x ∈ V := ⟨hi, hj⟩
    have hh := hg V i j inf_le_left inf_le_right ⟨x, hx⟩
    rw [Transition.value_edge z i j inf_le_left inf_le_right ⟨x, hx⟩]
    exact hh.symm
  have hL : ∀ (i j x : X) (hi : x ∈ U i) (hj : x ∈ U j),
      g j ⟨x, hj⟩ - g i ⟨x, hi⟩ ∈ L := by
    intro i j x hi hj
    rw [← hdiff i j x hi hj]
    exact hl _
  obtain ⟨f, hf, hfg⟩ := exists_holomorphic_to_translationQuotient hU g hL
  exact ⟨U, hU, hu, z, hz, hzy, g, f, hf, hfg, hdiff⟩

end ComplexGeometry
