module

import ComplexGeometry.Fibration.Period.Map.PeriodLiftPullback
import ComplexGeometry.Manifold.Translation.TranslationLifts
import ComplexGeometry.Sheaf.Period.Exponential.PeriodCocycle
public import ANNS.ChapterII.CechBaseSingular
public import ANNS.ChapterII.TransitionEdges
public import ComplexGeometry.Torus.TranslationProjection

/-!
# A class on the translation quotient represented by every system of local lifts
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open ANNS.ChapterII

namespace ComplexGeometry

variable {P : Type} [AddCommGroup P] {L : Submodule ℤ ℂ} [DiscreteTopology L] (k : P →+ ℂ)

theorem exists_translationClass (hinj : Function.Injective k)
    (hk : ∀ z ∈ L, ∃ a, k a = z) :
    let T := TopCat.of (AddAction.orbitRel.Quotient L ℂ)
    ∃ c : Hs (GX T P) 1, ∀ {Y : TopCat.{0}} (f : Y ⟶ T)
      {V : Y → Opens Y} (_ : ∀ i, i ∈ V i) (hv : iSup V = ⊤)
      (t : A (GX Y P) V 1) (ht : d (GX Y P) V 1 t = 0)
      (g : ∀ i, V i → ℂ) (_ : ∀ i, Continuous (g i))
      (_ : ∀ (i : Y) (y : V i), f y.val = translationProjection L (g i y))
      (_ : ∀ (i j y : Y) (hi : y ∈ V i) (hj : y ∈ V j),
        k (Transition.value t i j y) = g j ⟨y, hj⟩ - g i ⟨y, hi⟩),
      BaseMap.pullConstant f P 1 c = kappa (GX Y P) 1 hv (cl t ht) := by
  obtain ⟨U, hU, hu, u, hcu, hpu⟩ := exists_translationProjection_lifts L
  have hL (i j : AddAction.orbitRel.Quotient L ℂ) (x : AddAction.orbitRel.Quotient L ℂ)
      (hi : x ∈ U i) (hj : x ∈ U j) : u j ⟨x, hj⟩ - u i ⟨x, hi⟩ ∈ L := by
    apply (translationProjection_eq_iff L).mp
    rw [hpu j ⟨x, hj⟩, hpu i ⟨x, hi⟩]
  obtain ⟨z, hz, huz⟩ := exists_period_cocycle (X := TopCat.of (AddAction.orbitRel.Quotient L ℂ))
    (U := U) k hinj hk u hcu hL
  refine ⟨kappa (GX _ P) 1 hu (cl z hz), ?_⟩
  intro Y f V hV hv t ht g hcg hpg hvg
  apply pullConstant_eq_of_period_lifts k f hinj hk hU hu hV hv z t hz ht u g hcu hcg
  · intro i y hi hj
    apply (translationProjection_eq_iff L).mp
    rw [hpu (f i) ⟨f y, hi⟩, ← hpg i ⟨y, hj⟩]
  · exact huz
  · exact hvg

end ComplexGeometry
