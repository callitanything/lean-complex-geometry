module

import ComplexGeometry.Topology.Cohomology.Cech.CupTransition
public import ANNS.ChapterII.TransitionEdges

/-!
# Apply a rational character to a locally constant cocycle
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory TopologicalSpace ANNS.ChapterII
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison

variable {X : TopCat.{0}} {ι P : Type} [AddCommGroup P] {U : ι → Opens X}

def characterCochain (x : P →+ ℚ) (t : A (GX X P) U 1) : A (GX X ℚ) U 1 :=
  cm U (coefficient X x.toIntLinearMap) 1 t

theorem characterCochain_value (x : P →+ ℚ) (t : A (GX X P) U 1)
    (i j : ι) (p : X) (hi : p ∈ U i) (hj : p ∈ U j) :
    Transition.value (characterCochain x t) i j p = x (Transition.value t i j p) := by
  apply transition_value_of_formula (f := fun i j p ↦ x (Transition.value t i j p)) _ i j p hi hj
  intro k q
  rw [Transition.value_eq]
  rfl

theorem characterCochain_closed (x : P →+ ℚ) {t : A (GX X P) U 1} (ht : d (GX X P) U 1 t = 0) :
    d (GX X ℚ) U 1 (characterCochain x t) = 0 := by
  rw [characterCochain,d_cm,ht,map_zero]

end ComplexGeometry.Singular
