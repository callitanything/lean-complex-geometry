module

public import ComplexGeometry.Topology.Cohomology.Cech.RationalCharacter

/-!
# From the alternating difference to a triangular lift
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory TopologicalSpace ANNS.ChapterII
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison

variable {X : TopCat.{0}} {ι : Type} {U : ι → Opens X}

private theorem correct_product {x y u v r s t : ℚ} (h : r + s - t = x * v - u * y) :
    (x * y - r) / 2 + (u * v - s) / 2 + x * v = ((x + u) * (y + v) - t) / 2 := by
  rw [show t = r + s - (x * v - u * y) by rw [← h,sub_sub_cancel]]
  ring

/-- Half the pointwise product corrects the symmetric part. The
alternating primitive enters with the opposite sign. -/
theorem exists_twistedLift_of_alternating_difference
    {x y c : A (GX X ℚ) U 1} (hx : d (GX X ℚ) U 1 x = 0) (hy : d (GX X ℚ) U 1 y = 0)
    (h : ∀ (i j k : ι) (p : X), p ∈ U i → p ∈ U j → p ∈ U k →
      Transition.value c i j p + Transition.value c j k p - Transition.value c i k p =
        Transition.value x i j p * Transition.value y j k p -
          Transition.value x j k p * Transition.value y i j p) :
    ∃ u, IsTwistedLift x y u := by
  let u : A (GX X ℚ) U 1 := fun t ↦
    ⟨fun p ↦ ((x t).val p * (y t).val p - (c t).val p) / 2,
      (((x t).property.mul (y t).property).sub (c t).property).comp (fun z ↦ z / 2)⟩
  have hu (i j : ι) (p : X) (hi : p ∈ U i) (hj : p ∈ U j) :
      Transition.value u i j p = (Transition.value x i j p * Transition.value y i j p -
        Transition.value c i j p) / 2 := by
    apply transition_value_of_formula (f := fun i j p ↦
      (Transition.value x i j p * Transition.value y i j p - Transition.value c i j p) / 2)
      _ i j p hi hj
    intro t q
    rw [Transition.value_eq,Transition.value_eq,Transition.value_eq]
  refine ⟨u,fun i j k p hi hj hk ↦ ?_⟩
  rw [hu i j p hi hj,hu j k p hj hk,hu i k p hi hk,
    ← Transition.value_add x hx i j k p hi hj hk,← Transition.value_add y hy i j k p hi hj hk]
  exact correct_product (h i j k p hi hj hk)

end ComplexGeometry.Singular
