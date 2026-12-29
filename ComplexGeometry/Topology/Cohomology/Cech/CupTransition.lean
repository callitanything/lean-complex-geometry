module

public import ANNS.ChapterII.TransitionEdges
public import Mathlib.Tactic.Ring

/-!
# Lifting a scalar Čech cocycle to an upper triangular extension
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory TopologicalSpace ANNS.ChapterII
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison

variable {X : TopCat.{0}} {ι : Type} {U : ι → Opens X}

/-- In frame `i`, the coordinates on the edge from `i` to `j` are
`(cᵢⱼ, yᵢⱼ)`. The transition from frame `j` to `i` adds `xᵢⱼ` times
the second coordinate to the first. Only the first coordinate equation
is imposed here. The second one is the scalar cocycle equation for `y`. -/
def IsTwistedLift (x y c : A (GX X ℚ) U 1) : Prop :=
  ∀ (i j k : ι) (p : X), p ∈ U i → p ∈ U j → p ∈ U k →
    Transition.value c i j p + Transition.value c j k p +
      Transition.value x i j p * Transition.value y j k p = Transition.value c i k p

theorem transition_value_of_formula {G : Type} [AddCommGroup G]
    {a : A (GX X G) U 1} {f : ι → ι → X → G}
    (ha : ∀ (t : Fin 2 → ι) (p : meet U t), (a t).val p = f (t 0) (t 1) p)
    (i j : ι) (p : X) (hi : p ∈ U i) (hj : p ∈ U j) :
    Transition.value a i j p = f i j p := by
  have hp : p ∈ meet U ![i,j] := by
    intro k
    fin_cases k <;> assumption
  exact (Transition.value_eq a ![i,j] ⟨p,hp⟩).trans (ha ![i,j] ⟨p,hp⟩)

/-- Every scalar cocycle lifts to its own extension using half the square. -/
theorem exists_twistedLift_self {x : A (GX X ℚ) U 1} (hx : d (GX X ℚ) U 1 x = 0) :
    ∃ c, IsTwistedLift x x c := by
  let c : A (GX X ℚ) U 1 := fun t ↦
    ⟨fun p ↦ (x t).val p ^ 2 / 2, (x t).property.comp (fun z ↦ z ^ 2 / 2)⟩
  have hc (i j : ι) (p : X) (hi : p ∈ U i) (hj : p ∈ U j) :
      Transition.value c i j p = Transition.value x i j p ^ 2 / 2 := by
    apply transition_value_of_formula (f := fun i j p ↦ Transition.value x i j p ^ 2 / 2)
      _ i j p hi hj
    intro t y
    rw [Transition.value_eq]
  refine ⟨c, fun i j k p hi hj hk ↦ ?_⟩
  rw [hc i j p hi hj, hc j k p hj hk, hc i k p hi hk,
    ← Transition.value_add x hx i j k p hi hj hk]
  ring

end ComplexGeometry.Singular
