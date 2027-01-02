module

import ComplexGeometry.Topology.Cohomology.Cech.SkewCorrection
public import ComplexGeometry.Topology.Cohomology.Cech.CupTransition
public import ComplexGeometry.Topology.Cohomology.Cech.RationalCharacter

/-!
# Alternating period relations give lifts of rational characters
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory TopologicalSpace ANNS.ChapterII
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison

variable {X : TopCat.{0}} {ι P G : Type} [AddCommGroup P] [AddCommGroup G] {U : ι → Opens X}

theorem exists_twistedLift_of_characters
    {t : A (GX X P) U 1} (ht : d (GX X P) U 1 t = 0)
    (x y : P →+ ℚ) (c : A (GX X G) U 1) (l : G →+ ℚ)
    (h : ∀ (i j k : ι) (p : X), p ∈ U i → p ∈ U j → p ∈ U k →
      l (Transition.value c i j p + Transition.value c j k p - Transition.value c i k p) =
        x (Transition.value t i j p) * y (Transition.value t j k p) -
          x (Transition.value t j k p) * y (Transition.value t i j p)) :
    ∃ u, IsTwistedLift (characterCochain x t) (characterCochain y t) u := by
  apply exists_twistedLift_of_alternating_difference
    (c := characterCochain l c) (characterCochain_closed x ht) (characterCochain_closed y ht)
  intro i j k p hi hj hk
  rw [characterCochain_value _ _ _ _ _ hi hj,characterCochain_value _ _ _ _ _ hj hk,
    characterCochain_value _ _ _ _ _ hi hk,characterCochain_value _ _ _ _ _ hi hj,
    characterCochain_value _ _ _ _ _ hj hk,characterCochain_value _ _ _ _ _ hj hk,
    characterCochain_value _ _ _ _ _ hi hj,← map_add,← map_sub]
  exact h i j k p hi hj hk

end ComplexGeometry.Singular
