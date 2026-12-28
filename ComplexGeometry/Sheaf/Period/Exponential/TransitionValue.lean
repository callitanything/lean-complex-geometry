module

public import ANNS.ChapterII.TransitionEdges
public import ANNS.ChapterII.CechBaseSingular

/-!
# Values of locally constant cocycles under refinement and pullback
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

variable {X Y : TopCat.{0}} {P : Type} [AddCommGroup P] {ι κ : Type}
  {U : ι → Opens X} {V : κ → Opens X}

set_option backward.isDefEq.respectTransparency false in
theorem transitionValue_pull (r : Refinement U V) (z : A (GX X P) U 1)
    (i j : κ) (x : X) (hi : x ∈ V i) (hj : x ∈ V j) :
    Transition.value (pull (GX X P).obj r 1 z) i j x =
      Transition.value z (r.index i) (r.index j) x := by
  have hx : x ∈ meet V ![i, j] := by
    intro k
    fin_cases k <;> assumption
  have hy : x ∈ meet U (r.index ∘ ![i, j]) := by
    intro k
    fin_cases k
    · exact r.le i hi
    · exact r.le j hj
  have h₁ := Transition.value_eq (pull (GX X P).obj r 1 z) ![i, j] ⟨x, hx⟩
  have h₂ := Transition.value_eq z (r.index ∘ ![i, j]) ⟨x, hy⟩
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂
  rw [h₁, h₂]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem transitionValue_onC (f : Y ⟶ X) (z : A (GX X P) U 1)
    (i j : ι) (y : Y) (hi : f y ∈ U i) (hj : f y ∈ U j) :
    Transition.value (BaseMap.onC f (BaseMap.constant f P) U 1 z) i j y =
      Transition.value z i j (f y) := by
  have hx : y ∈ meet (BaseMap.family f U) ![i, j] := by
    intro k
    fin_cases k <;> assumption
  have hy : f y ∈ meet U ![i, j] := by
    intro k
    fin_cases k <;> assumption
  have h₁ := Transition.value_eq (BaseMap.onC f (BaseMap.constant f P) U 1 z) ![i, j] ⟨y, hx⟩
  have h₂ := Transition.value_eq z ![i, j] ⟨f y, hy⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂
  rw [h₁, h₂]
  rfl

end ComplexGeometry
